//! Embed the committed guest ELF when it exists, so an installed `pico-lean` carries the program
//! whose vkey verifiers pin. Without it, `prove` and `vkey` need `--elf`.
fn main() {
    let elf =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../guest/elf/pico-lean-guest.elf");
    println!("cargo:rerun-if-changed={}", elf.display());
    println!("cargo::rustc-check-cfg=cfg(pico_lean_embedded_elf)");
    if elf.is_file() {
        println!("cargo:rustc-cfg=pico_lean_embedded_elf");
        println!(
            "cargo:rustc-env=PICO_LEAN_GUEST_ELF={}",
            elf.canonicalize().unwrap().display()
        );
    }
}
