// The Poseidon2 table of the kernel circuit, one row per request.
#include "fp.h"
#include "launcher.cuh"
#include "poseidon2.cuh"
#include <cstddef>
#include <cstdint>

// export flag, input, 8 full rounds of 16 S-box registers and 16 post-states, 13 partial rounds
// of one register and one post-state, and the permute and compress multiplicities.
static constexpr size_t TABLE_WIDTH = 1 + 16 + 8 * 32 + 13 * 2 + 2;

// `PoseidonRequest` in crates/vlean-gpu-witness/src/kernel/poseidon.rs.
struct PoseidonRequest {
    Fp input[16];
    Fp output[8];
    Fp mult;
};
static_assert(sizeof(PoseidonRequest) == 100, "request layout");

// Writes the cells of one row of a column-major matrix from left to right.
struct RowWriter {
    Fp *cell;
    size_t height;

    __device__ __forceinline__ void push(Fp value) {
        *cell = value;
        cell += height;
    }
};

// x^7 with the register x^3.
static __device__ __forceinline__ Fp sbox(Fp x, RowWriter &row) {
    Fp x3 = x * x * x;
    row.push(x3);
    return x3 * x3 * x;
}

static __device__ __forceinline__ void full_round(Fp *state, const Fp *constants, RowWriter &row) {
    for (size_t i = 0; i < 16; i++) {
        state[i] = sbox(state[i] + constants[i], row);
    }
    poseidon2::multiply_by_m_ext(state);
    for (size_t i = 0; i < 16; i++) {
        row.push(state[i]);
    }
}

// Fills one row and leaves the permuted input in `state`.
static __device__ void permutation_row(Fp *state, Fp mult, RowWriter row) {
    row.push(Fp::one());
    for (size_t i = 0; i < 16; i++) {
        row.push(state[i]);
    }
    poseidon2::multiply_by_m_ext(state);
    for (size_t r = 0; r < 4; r++) {
        full_round(state, poseidon2::INITIAL_ROUND_CONSTANTS + 16 * r, row);
    }
    for (size_t r = 0; r < 13; r++) {
        state[0] = sbox(state[0] + poseidon2::INTERNAL_ROUND_CONSTANTS[r], row);
        row.push(state[0]);
        poseidon2::internal_layer_mat_mul(state);
    }
    for (size_t r = 0; r < 4; r++) {
        full_round(state, poseidon2::TERMINAL_ROUND_CONSTANTS + 16 * r, row);
    }
    row.push(Fp::zero());
    row.push(mult);
}

__global__ void kernel_poseidon2_rows(
    Fp *trace,
    size_t height,
    const PoseidonRequest *requests,
    size_t num_requests,
    uint32_t *wrong_outputs
) {
    size_t index = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (index >= height) {
        return;
    }
    bool live = index < num_requests;
    Fp state[16];
    for (size_t i = 0; i < 16; i++) {
        state[i] = live ? requests[index].input[i] : Fp::zero();
    }
    Fp mult = live ? requests[index].mult : Fp::zero();
    permutation_row(state, mult, RowWriter{trace + index, height});
    if (mult != Fp::zero()) {
        bool equal = true;
        for (size_t i = 0; i < 8; i++) {
            equal &= state[i] == requests[index].output[i];
        }
        if (!equal) {
            atomicAdd(wrong_outputs, 1u);
        }
    }
}

// `wrong_outputs` must hold zero. It receives the number of requests with a non-zero multiplicity
// whose claimed output differs from the permutation.
extern "C" int _vlean_kernel_poseidon2_trace(
    Fp *trace,
    size_t height,
    size_t width,
    const PoseidonRequest *requests,
    size_t num_requests,
    uint32_t *wrong_outputs,
    cudaStream_t stream
) {
    if (width != TABLE_WIDTH || num_requests > height) {
        return cudaErrorInvalidValue;
    }
    auto [grid, block] = kernel_launch_params(height, 256);
    kernel_poseidon2_rows<<<grid, block, 0, stream>>>(
        trace, height, requests, num_requests, wrong_outputs
    );
    return CHECK_KERNEL();
}
