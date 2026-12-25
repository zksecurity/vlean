// The two range tables of the kernel circuit, counted from the tables that request them.
#include "fp.h"
#include "launcher.cuh"
#include <cstddef>
#include <cstdint>

// The types and constants of crates/vlean-cuda-worker/src/range_trace/program.rs.
static constexpr uint32_t MAX_REGISTERS = 8;
static constexpr uint32_t NUM_TABLES = 2;

// The first bin of a table. The bins of both tables are contiguous.
__host__ __device__ constexpr uint32_t table_start(uint32_t table) {
    return table == 0 ? 0 : table == 1 ? 1 << 16 : (1 << 16) + (1 << 12);
}

__host__ __device__ constexpr uint32_t table_size(uint32_t table) {
    return table_start(table + 1) - table_start(table);
}

enum Code : uint32_t { ADD, SUB, MUL, REQUEST };
enum Tag : uint32_t { REGISTER, LOCAL, NEXT, CONSTANT };

struct Op {
    uint32_t code;
    uint32_t dst;
    uint32_t a;
    uint32_t b;
};
static_assert(sizeof(Op) == 16, "op layout");

struct Row {
    const Fp *trace;
    const Fp *constants;
    size_t height;
    size_t local;
    size_t next;
    Fp registers[MAX_REGISTERS];

    __device__ __forceinline__ Fp read(uint32_t operand) const {
        uint32_t index = operand & ((1u << 30) - 1);
        switch (operand >> 30) {
        case REGISTER:
            return registers[index];
        case LOCAL:
            return trace[index * height + local];
        case NEXT:
            return trace[index * height + next];
        default:
            return constants[index];
        }
    }
};

// Adds `count` to a bin. Neighbouring rows often make the same request (zero above all), so each
// warp sends equal requests as one atomic. Every thread of the warp must call this.
static __device__ __forceinline__ void request(
    Fp count,
    Fp value,
    uint32_t table,
    uint64_t *bins,
    uint32_t *out_of_range
) {
    uint32_t bin = value.asUInt32();
    uint64_t key = (static_cast<uint64_t>(bin) << 32) | count.asRaw();
    uint32_t equal = __match_any_sync(0xffffffffu, key);
    bool leader = __ffs(equal) - 1 == static_cast<int>(threadIdx.x % 32);
    if (!leader || count == Fp::zero()) {
        return;
    }
    uint32_t requests = __popc(equal);
    if (bin >= table_size(table)) {
        atomicAdd(out_of_range, requests);
        return;
    }
    // Montgomery form is linear, so the raw words can be summed and reduced at the end.
    atomicAdd(
        reinterpret_cast<unsigned long long *>(bins + table_start(table) + bin),
        static_cast<unsigned long long>(count.asRaw()) * requests
    );
}

__global__ void kernel_range_requests(
    const Fp *trace,
    size_t height,
    const Op *ops,
    size_t num_ops,
    const Fp *constants,
    uint64_t *bins,
    uint32_t *out_of_range
) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    // Threads past the end run on row zero without counting, to keep every warp whole.
    bool live = index < height;
    Row row;
    row.trace = trace;
    row.constants = constants;
    row.height = height;
    row.local = live ? index : 0;
    row.next = row.local + 1 == height ? 0 : row.local + 1;
    for (size_t i = 0; i < num_ops; i++) {
        Op op = ops[i];
        Fp a = row.read(op.a);
        if (op.code == REQUEST) {
            // Rows of one group member are adjacent, so a warp often skips the other members.
            Fp count = live ? a : Fp::zero();
            if (__any_sync(0xffffffffu, count != Fp::zero())) {
                request(count, row.read(op.b), op.dst, bins, out_of_range);
            }
            continue;
        }
        Fp b = row.read(op.b);
        switch (op.code) {
        case ADD:
            row.registers[op.dst] = a + b;
            break;
        case SUB:
            row.registers[op.dst] = a - b;
            break;
        default:
            row.registers[op.dst] = a * b;
        }
    }
}

__global__ void kernel_range_reduce(uint64_t *bins) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (index < table_start(NUM_TABLES)) {
        bins[index] %= Fp::P;
    }
}

__global__ void kernel_range_table(Fp *trace, size_t height, const uint64_t *bins) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (index >= height) {
        return;
    }
    trace[index] = Fp(static_cast<uint32_t>(index));
    trace[height + index] = Fp::fromRaw(static_cast<uint32_t>(bins[index] % Fp::P));
}

// Adds the requests of one table to `bins`, which hold one sum per value of both range tables.
// `out_of_range` grows by the number of requests with a non-zero count and no bin.
extern "C" int _vlean_kernel_range_requests(
    const Fp *trace,
    size_t height,
    const Op *ops,
    size_t num_ops,
    const Fp *constants,
    uint64_t *bins,
    uint32_t *out_of_range,
    cudaStream_t stream
) {
    // Whole warps, even for a table of one row.
    dim3 block(256, 1, 1);
    dim3 grid(div_ceil(height, block.x), 1, 1);
    kernel_range_requests<<<grid, block, 0, stream>>>(
        trace, height, ops, num_ops, constants, bins, out_of_range
    );
    return CHECK_KERNEL();
}

// Reduces every bin below the field modulus.
extern "C" int _vlean_kernel_range_reduce(uint64_t *bins, cudaStream_t stream) {
    auto [grid, block] = kernel_launch_params(table_start(NUM_TABLES), 256);
    kernel_range_reduce<<<grid, block, 0, stream>>>(bins);
    return CHECK_KERNEL();
}

// Writes the columns `value` and `mult` of range table `table`.
extern "C" int _vlean_kernel_range_table(
    Fp *trace,
    size_t height,
    size_t table,
    const uint64_t *bins,
    cudaStream_t stream
) {
    if (table >= NUM_TABLES || height != table_size(table)) {
        return cudaErrorInvalidValue;
    }
    auto [grid, block] = kernel_launch_params(height, 256);
    kernel_range_table<<<grid, block, 0, stream>>>(trace, height, bins + table_start(table));
    return CHECK_KERNEL();
}
