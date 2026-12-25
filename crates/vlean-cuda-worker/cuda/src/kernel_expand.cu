// The ordinary tables of the kernel circuit, from packed input columns and records, and the
// multiplicities of their providers.
//
// The host lowers both to flat programs. See crates/vlean-gpu-witness/src/kernel/witness/compact.rs,
// which also has a host version of every step.
#include "fp.h"
#include "launcher.cuh"
#include "poseidon2.cuh"
#include <cstddef>
#include <cstdint>

struct Term {
    uint32_t cell;
    Fp coefficient;
};

static constexpr uint32_t NEXT = 1u << 31;
static constexpr uint32_t PUBLIC = 1u << 30;

struct Linear {
    Fp offset;
    uint32_t start;
    uint32_t len;
};

enum Code : uint32_t {
    INPUT,
    RECORD,
    SAME_RECORD,
    PRODUCT,
    IS_ZERO,
    INVERSE,
    BIT,
    LOW,
    HIGH,
    SMALLER,
    NEXT_ROW,
    COMPRESS,
    DIGEST,
    MULT,
};

struct Step {
    uint32_t code;
    uint32_t column;
    uint32_t a;
    uint32_t b;
    uint32_t c;
};

struct Span {
    uint32_t first_step;
    uint32_t steps;
    uint32_t first_row;
    uint32_t rows;
    uint32_t live;
    uint32_t inputs;
    uint64_t first_input;
    uint32_t first_public;
    uint32_t member;
};

struct BusIndex {
    uint32_t start;
    uint32_t dense;
    uint32_t sparse;
    uint32_t first_value;
};

struct Lookup {
    uint32_t bus;
    uint32_t message;
    uint32_t len;
    uint32_t counts[2];
    uint32_t balanced;
};

struct Provider {
    uint32_t bus;
    uint32_t message;
    uint32_t len;
    uint32_t selector;
    uint32_t gate;
    uint32_t column;
};

static_assert(sizeof(Term) == 8, "term layout");
static_assert(sizeof(Linear) == 12, "linear layout");
static_assert(sizeof(Step) == 20, "step layout");
static_assert(sizeof(Span) == 40, "span layout");
static_assert(sizeof(BusIndex) == 16, "bus layout");
static_assert(sizeof(Lookup) == 24, "lookup layout");
static_assert(sizeof(Provider) == 24, "provider layout");

// The structures below are defined again in crates/vlean-cuda-worker/src/expansion.rs.
struct Programs {
    const Step *steps;
    const Linear *linears;
    const Term *terms;
    const Lookup *lookups;
    const Provider *providers;
};

struct Records {
    const BusIndex *buses;
    const uint32_t *index;
    const Fp *values;
};

struct Table {
    Fp *trace;
    uint64_t height;
    const Fp *public_values;
};

// `PoseidonRequest` in crates/vlean-gpu-witness/src/kernel/poseidon.rs.
struct PoseidonRequest {
    Fp input[16];
    Fp output[8];
    Fp mult;
};
static_assert(sizeof(PoseidonRequest) == 100, "request layout");

// Records by their one-based position. Zero is no record.
static __device__ uint32_t find_record(const Records &records, uint32_t bus_number, uint32_t id) {
    BusIndex bus = records.buses[bus_number];
    const uint32_t *index = records.index + bus.start;
    if (id < bus.dense) {
        return index[id] == 0 ? 0 : bus.first_value + index[id];
    }
    const uint32_t *ids = index + bus.dense;
    uint32_t low = 0;
    uint32_t high = bus.sparse;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2;
        if (ids[middle] < id) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    return low < bus.sparse && ids[low] == id ? bus.first_value + ids[bus.sparse + low] : 0;
}

// One row while its columns are filled from left to right.
struct Filler {
    Programs programs;
    const Fp *inputs;
    const Fp *public_values;
    Fp *cells;
    size_t height;
    // Within the span.
    uint32_t row;
    uint32_t live;
    uint32_t width;

    __device__ __forceinline__ Fp input(uint32_t i, uint32_t position) const {
        return i < live ? inputs[static_cast<size_t>(i) * width + position] : Fp::zero();
    }

    __device__ Fp eval(uint32_t id) const {
        Linear linear = programs.linears[id];
        Fp sum = linear.offset;
        for (uint32_t i = 0; i < linear.len; i++) {
            Term term = programs.terms[linear.start + i];
            Fp value;
            if (term.cell & NEXT) {
                value = input(row + 1, term.cell ^ NEXT);
            } else if (term.cell & PUBLIC) {
                value = public_values[term.cell ^ PUBLIC];
            } else {
                value = cells[term.cell * height];
            }
            sum += term.coefficient * value;
        }
        return sum;
    }
};

static __device__ __noinline__ void compress(const Filler &row, uint32_t first, Fp *digest) {
    Fp state[16];
    for (uint32_t i = 0; i < 16; i++) {
        state[i] = row.eval(first + i);
        if (i < 8) {
            digest[i] = state[i];
        }
    }
    poseidon2::poseidon2_mix(state);
    for (uint32_t i = 0; i < 8; i++) {
        digest[i] += state[i];
    }
}

__global__ void kernel_expand_span(
    Programs programs,
    Records records,
    const Fp *inputs,
    Table table,
    Span span
) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (index >= span.rows) {
        return;
    }
    Filler row;
    row.programs = programs;
    row.inputs = inputs + span.first_input;
    row.public_values = table.public_values;
    row.cells = table.trace + span.first_row + index;
    row.height = table.height;
    row.row = static_cast<uint32_t>(index);
    row.live = span.live;
    row.width = span.inputs;

    uint32_t record = 0;
    Fp digest[8];
    for (uint32_t i = 0; i < span.steps; i++) {
        Step step = programs.steps[span.first_step + i];
        Fp value = Fp::zero();
        switch (step.code) {
        case INPUT:
            value = row.input(row.row, step.a);
            break;
        case RECORD:
            record = find_record(records, step.b, row.eval(step.a).asUInt32());
            [[fallthrough]];
        case SAME_RECORD:
            if (record != 0) {
                value = records.values[static_cast<size_t>(record) - 1 + step.c];
            }
            break;
        case PRODUCT:
            value = row.eval(step.a) * row.eval(step.b);
            break;
        case IS_ZERO:
            value = Fp(static_cast<uint32_t>(row.eval(step.a) == Fp::zero()));
            break;
        case INVERSE: {
            Fp x = row.eval(step.a);
            value = x == Fp::zero() ? x : inv(x);
            break;
        }
        case BIT:
            value = Fp((row.eval(step.a).asUInt32() >> step.c) & 1);
            break;
        case LOW:
            value = Fp(row.eval(step.a).asUInt32() & 0xffff);
            break;
        case HIGH:
            value = Fp(row.eval(step.a).asUInt32() >> 16);
            break;
        case SMALLER:
            value = Fp(static_cast<uint32_t>(
                row.eval(step.a).asUInt32() < row.eval(step.b).asUInt32()
            ));
            break;
        case NEXT_ROW:
            if (row.row + 1 != span.rows) {
                value = row.eval(step.a);
            }
            break;
        case COMPRESS:
            compress(row, step.a, digest);
            value = digest[0];
            break;
        case DIGEST:
            value = digest[step.c];
            break;
        default:
            break;
        }
        row.cells[step.column * row.height] = value;
    }
}

// A finished row.
struct Row {
    Programs programs;
    Table table;
    size_t local;
    size_t next;

    __device__ Row(const Programs &programs, const Table &table, size_t row)
        : programs(programs), table(table), local(row),
          next(row + 1 == table.height ? 0 : row + 1) {}

    __device__ Fp eval(uint32_t id) const {
        Linear linear = programs.linears[id];
        Fp sum = linear.offset;
        for (uint32_t i = 0; i < linear.len; i++) {
            Term term = programs.terms[linear.start + i];
            Fp value;
            if (term.cell & NEXT) {
                value = table.trace[(term.cell ^ NEXT) * table.height + next];
            } else if (term.cell & PUBLIC) {
                value = table.public_values[term.cell ^ PUBLIC];
            } else {
                value = table.trace[term.cell * table.height + local];
            }
            sum += term.coefficient * value;
        }
        return sum;
    }
};

// Two independent hashes of a message. `key` finds its slot and is never zero. `check` is a
// polynomial in a point that depends on the seed. It exposes different messages with equal keys.
struct Fingerprint {
    uint64_t key;
    Fp check;
};

static __device__ __forceinline__ uint64_t mix(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdull;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ull;
    return x ^ (x >> 33);
}

static __device__ Fingerprint
fingerprint(const Row &row, uint32_t bus, uint32_t message, uint32_t len, uint64_t seed) {
    uint64_t key = mix(seed + bus);
    Fp point(static_cast<uint32_t>(mix(~seed) >> 34));
    Fp check(bus + 1);
    for (uint32_t i = 0; i < len; i++) {
        Fp limb = row.eval(message + i);
        key = (key ^ limb.asRaw()) * 0x9e3779b97f4a7c15ull;
        key ^= key >> 32;
        check = check * point + limb;
    }
    key = mix(key);
    return {key == 0 ? 1 : key, check};
}

// Open addressing. One set of slots has a key per provided message, the other a key per message
// of a balanced lookup. At most half of the slots are used.
struct Slots {
    uint64_t *keys;
    // The complement of the least place that has the message. See `place`.
    uint64_t *places;
    // Counts, and counts times `check`, as sums of Montgomery words.
    uint64_t *sums;
    uint64_t *checks;
    uint64_t mask;
};

// Table, row, and lookup or provider, in the order in which the CPU witness visits them.
__device__ __forceinline__ uint64_t place(uint32_t table, uint64_t row, uint32_t item) {
    return static_cast<uint64_t>(table) << 52 | row << 20 | item;
}

struct Counters {
    uint32_t missing;
    // One more than the largest bus with a missing provider or an unbalanced message.
    uint32_t bus;
    uint32_t unbalanced;
    uint32_t collisions;
    // Distinct messages on the bus of the Poseidon2 table.
    uint32_t requests;
    // Requests written so far.
    uint32_t written;
};

using ull = unsigned long long;

static __device__ __forceinline__ ull *atomic(uint64_t *word) {
    return reinterpret_cast<ull *>(word);
}

// Returns the slot, and whether this call was the first with its key.
static __device__ bool claim(const Slots &slots, uint64_t key, uint64_t &slot) {
    for (slot = key & slots.mask;; slot = (slot + 1) & slots.mask) {
        uint64_t found = slots.keys[slot];
        if (found == 0) {
            found = atomicCAS(atomic(slots.keys + slot), 0ull, static_cast<ull>(key));
            if (found == 0) {
                return true;
            }
        }
        if (found == key) {
            return false;
        }
    }
}

static __device__ __forceinline__ void
add(const Slots &slots, uint64_t slot, Fp count, Fp check) {
    atomicAdd(atomic(slots.sums + slot), static_cast<ull>(count.asRaw()));
    Fp product = count * check;
    atomicAdd(atomic(slots.checks + slot), static_cast<ull>(product.asRaw()));
}

__global__ void kernel_expand_providers(
    Programs programs,
    Table table,
    uint32_t table_index,
    Span span,
    uint32_t first,
    uint32_t last,
    uint64_t seed,
    Slots slots
) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (index >= span.live) {
        return;
    }
    Row row(programs, table, span.first_row + index);
    for (uint32_t i = first; i < last; i++) {
        Provider provider = programs.providers[i];
        if (table.trace[provider.selector * table.height + row.local] != Fp::one() ||
            row.eval(provider.gate) != Fp::one()) {
            continue;
        }
        Fingerprint print = fingerprint(row, provider.bus, provider.message, provider.len, seed);
        uint64_t slot;
        claim(slots, print.key, slot);
        atomicMax(
            atomic(slots.places + slot), static_cast<ull>(~place(table_index, row.local, i))
        );
    }
}

__global__ void kernel_expand_lookups(
    Programs programs,
    Table table,
    uint32_t table_index,
    Span span,
    uint32_t first,
    uint32_t last,
    uint64_t seed,
    uint32_t poseidon_bus,
    Slots provided,
    Slots balanced,
    Counters *counters
) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (index >= span.rows) {
        return;
    }
    Row row(programs, table, span.first_row + index);
    for (uint32_t i = first; i < last; i++) {
        Lookup lookup = programs.lookups[i];
        Fp count = row.eval(lookup.counts[0]);
        if (count == Fp::zero()) {
            continue;
        }
        count *= row.eval(lookup.counts[1]);
        if (count == Fp::zero()) {
            continue;
        }
        Fingerprint print = fingerprint(row, lookup.bus, lookup.message, lookup.len, seed);
        uint64_t slot;
        if (lookup.balanced) {
            if (claim(balanced, print.key, slot) && lookup.bus == poseidon_bus) {
                atomicAdd(&counters->requests, 1u);
            }
            atomicMax(
                atomic(balanced.places + slot), static_cast<ull>(~place(table_index, row.local, i))
            );
            add(balanced, slot, count, print.check);
            continue;
        }
        slot = print.key & provided.mask;
        uint64_t found;
        while ((found = provided.keys[slot]) != print.key && found != 0) {
            slot = (slot + 1) & provided.mask;
        }
        if (found == 0) {
            atomicAdd(&counters->missing, 1u);
            atomicMax(&counters->bus, lookup.bus + 1);
            continue;
        }
        add(provided, slot, count, print.check);
    }
}

// The table row and the lookup or provider index of an occupied slot.
struct Origin {
    uint32_t table;
    uint64_t row;
    uint32_t item;

    __device__ explicit Origin(uint64_t complement) {
        uint64_t place = ~complement;
        table = static_cast<uint32_t>(place >> 52);
        row = (place >> 20) & 0xffffffffu;
        item = static_cast<uint32_t>(place & 0xfffff);
    }
};

static __device__ __forceinline__ Fp reduce(uint64_t sum) {
    return Fp::fromRaw(static_cast<uint32_t>(sum % Fp::P));
}

// Without `write`, only looks for collisions.
__global__ void kernel_expand_assign(
    Programs programs,
    const Table *tables,
    uint64_t seed,
    Slots slots,
    bool write,
    Counters *counters
) {
    size_t slot = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (slot > slots.mask || slots.keys[slot] == 0 || slots.checks[slot] + slots.sums[slot] == 0) {
        return;
    }
    Origin origin(slots.places[slot]);
    Table table = tables[origin.table];
    Provider provider = programs.providers[origin.item];
    Fp count = reduce(slots.sums[slot]);
    if (write) {
        table.trace[provider.column * table.height + origin.row] = count;
        return;
    }
    Row row(programs, table, origin.row);
    Fingerprint print = fingerprint(row, provider.bus, provider.message, provider.len, seed);
    if (Fp(count * print.check) != reduce(slots.checks[slot])) {
        atomicAdd(&counters->collisions, 1u);
    }
}

// Without `write`, looks for collisions and unbalanced messages.
__global__ void kernel_expand_balance(
    Programs programs,
    const Table *tables,
    uint64_t seed,
    uint32_t poseidon_bus,
    Slots slots,
    PoseidonRequest *requests,
    uint32_t num_requests,
    bool write,
    Counters *counters
) {
    size_t slot = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (slot > slots.mask || slots.keys[slot] == 0) {
        return;
    }
    Origin origin(slots.places[slot]);
    Row row(programs, tables[origin.table], origin.row);
    Lookup lookup = programs.lookups[origin.item];
    Fp count = reduce(slots.sums[slot]);
    if (!write) {
        Fingerprint print = fingerprint(row, lookup.bus, lookup.message, lookup.len, seed);
        if (Fp(count * print.check) != reduce(slots.checks[slot])) {
            atomicAdd(&counters->collisions, 1u);
        } else if (lookup.bus != poseidon_bus && count != Fp::zero()) {
            atomicAdd(&counters->unbalanced, 1u);
            atomicMax(&counters->bus, lookup.bus + 1);
        }
        return;
    }
    if (lookup.bus != poseidon_bus) {
        return;
    }
    uint32_t index = atomicAdd(&counters->written, 1u);
    if (index >= num_requests) {
        return;
    }
    PoseidonRequest &request = requests[index];
    for (uint32_t i = 0; i < 16; i++) {
        request.input[i] = row.eval(lookup.message + i);
    }
    for (uint32_t i = 0; i < 8; i++) {
        request.output[i] = row.eval(lookup.message + 16 + i);
    }
    request.mult = count;
}

extern "C" int _vlean_expand_span(
    const Programs *programs,
    const Records *records,
    const Fp *inputs,
    const Table *table,
    const Span *span,
    cudaStream_t stream
) {
    auto [grid, block] = kernel_launch_params(span->rows, 256);
    kernel_expand_span<<<grid, block, 0, stream>>>(*programs, *records, inputs, *table, *span);
    return CHECK_KERNEL();
}

// Enters the providers `first..last` of every live row of the span. The selector of a padding row
// is an input column, hence zero. The slots have no room for such rows.
extern "C" int _vlean_expand_providers(
    const Programs *programs,
    const Table *table,
    uint32_t table_index,
    const Span *span,
    uint32_t first,
    uint32_t last,
    uint64_t seed,
    const Slots *slots,
    cudaStream_t stream
) {
    auto [grid, block] = kernel_launch_params(span->live, 256);
    kernel_expand_providers<<<grid, block, 0, stream>>>(
        *programs, *table, table_index, *span, first, last, seed, *slots
    );
    return CHECK_KERNEL();
}

// Adds the lookups `first..last` of every row of the span, once all providers are entered.
extern "C" int _vlean_expand_lookups(
    const Programs *programs,
    const Table *table,
    uint32_t table_index,
    const Span *span,
    uint32_t first,
    uint32_t last,
    uint64_t seed,
    uint32_t poseidon_bus,
    const Slots *provided,
    const Slots *balanced,
    Counters *counters,
    cudaStream_t stream
) {
    auto [grid, block] = kernel_launch_params(span->rows, 256);
    kernel_expand_lookups<<<grid, block, 0, stream>>>(
        *programs,
        *table,
        table_index,
        *span,
        first,
        last,
        seed,
        poseidon_bus,
        *provided,
        *balanced,
        counters
    );
    return CHECK_KERNEL();
}

// First run without `write`. The second run fills the multiplicity columns and the
// `num_requests` Poseidon2 requests, in no particular order.
extern "C" int _vlean_expand_settle(
    const Programs *programs,
    const Table *tables,
    uint64_t seed,
    uint32_t poseidon_bus,
    const Slots *provided,
    const Slots *balanced,
    PoseidonRequest *requests,
    uint32_t num_requests,
    bool write,
    Counters *counters,
    cudaStream_t stream
) {
    auto [grid, block] = kernel_launch_params(provided->mask + 1, 256);
    kernel_expand_assign<<<grid, block, 0, stream>>>(
        *programs, tables, seed, *provided, write, counters
    );
    int error = CHECK_KERNEL();
    if (error != 0) {
        return error;
    }
    auto [balance_grid, balance_block] = kernel_launch_params(balanced->mask + 1, 256);
    kernel_expand_balance<<<balance_grid, balance_block, 0, stream>>>(
        *programs,
        tables,
        seed,
        poseidon_bus,
        *balanced,
        requests,
        num_requests,
        write,
        counters
    );
    return CHECK_KERNEL();
}
