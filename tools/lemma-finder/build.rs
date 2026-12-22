//! The service runs in the Lean toolchain image, whose glibc is older than the forge's. Rust's standard library
//! asks for two optional glibc 2.39 functions, and has a fallback where they are absent. Linked as null, they no
//! longer make the loader of an older glibc refuse the whole program.
//!
//! A static musl build would be sturdier, but the forge has no musl target for Rust (2026-12-22). A newer Rust may
//! probe other symbols: `objdump -T` on the binary shows which glibc versions it asks for.
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if std::env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("gnu") {
        for symbol in ["pidfd_spawnp", "pidfd_getpid"] {
            println!("cargo:rustc-link-arg-bins=-Wl,--defsym={symbol}=0");
        }
    }
}
