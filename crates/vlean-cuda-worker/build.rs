fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    #[cfg(feature = "cuda")]
    {
        use openvm_cuda_builder::{cuda_available, CudaBuilder};
        assert!(cuda_available(), "the cuda feature needs nvcc on PATH");
        // The pinned CUDA backend uses 32-bit offsets in these kernels.
        // Split wide matrices at the FFI boundary (see interpolation.rs).
        for kind in ["stage", "fused", "shared"] {
            println!("cargo:rustc-link-arg=-Wl,--wrap=_mle_interpolate_{kind}_2d");
        }
        let builder = CudaBuilder::new()
            .include_from_dep("DEP_CUDA_COMMON_INCLUDE")
            .library_name("vlean_kernel_trace")
            .file("cuda/src/kernel_expand.cu")
            .file("cuda/src/kernel_poseidon2.cu")
            .file("cuda/src/kernel_range.cu");
        builder.emit_link_directives();
        builder.build();
    }
}
