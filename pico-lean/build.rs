use std::{
    env,
    path::{Path, PathBuf},
    process::Command,
};

fn main() {
    // Embed the committed guest ELFs when they exist, so an installed `pico-lean` carries the
    // programs whose ids verifiers pin: the default guest, the guest of `--checker both`, and
    // the leaf and the aggregator of a proof made in several parts. Without one, `prove` and
    // `vkey` need `--elf` for that program.
    for (file, cfg, var) in [
        (
            "pico-lean-guest.elf",
            "pico_lean_embedded_elf",
            "PICO_LEAN_GUEST_ELF",
        ),
        (
            "pico-lean-guest-both.elf",
            "pico_lean_embedded_elf_both",
            "PICO_LEAN_GUEST_BOTH_ELF",
        ),
        (
            "pico-lean-leaf.elf",
            "pico_lean_embedded_elf_leaf",
            "PICO_LEAN_LEAF_ELF",
        ),
        (
            "pico-lean-agg.elf",
            "pico_lean_embedded_elf_agg",
            "PICO_LEAN_AGG_ELF",
        ),
    ] {
        let elf = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../guest/elf")
            .join(file);
        println!("cargo:rerun-if-changed={}", elf.display());
        println!("cargo::rustc-check-cfg=cfg({cfg})");
        if elf.is_file() {
            println!("cargo:rustc-cfg={cfg}");
            println!(
                "cargo:rustc-env={var}={}",
                elf.canonicalize().unwrap().display()
            );
        }
    }

    // Record the Pico checkout `pico-prover` comes from, so a gnark wrap can build `pico-gnark`
    // (gnark/ and its field-ffi) from the same revision as the linked prover.
    match pico_source() {
        Ok((root, workspace)) => {
            println!(
                "cargo:rerun-if-changed={}",
                workspace.join("Cargo.lock").display()
            );
            println!("cargo:rustc-env=PICO_LEAN_PICO_SRC={}", root.display());
        }
        Err(e) => println!(
            "cargo:warning=pico-lean cannot locate the Pico source ({e}); --groth16 and --plonk will need \
             PICO_GNARK_BIN or PICO_GNARK_IMAGE"
        ),
    }
}

/// The root of the Pico checkout (path or git) holding `pico-prover`, and this workspace's root.
fn pico_source() -> Result<(PathBuf, PathBuf), String> {
    let cargo = env::var("CARGO").map_err(|_| "CARGO is not set")?;
    let manifest = Path::new(&env::var("CARGO_MANIFEST_DIR").unwrap()).join("Cargo.toml");
    let target = env::var("TARGET").unwrap();
    let metadata = |offline: bool| {
        let mut cmd = Command::new(&cargo);
        cmd.args([
            "metadata",
            "--format-version",
            "1",
            "--filter-platform",
            &target,
        ]);
        if offline {
            cmd.arg("--offline");
        }
        cmd.arg("--manifest-path").arg(&manifest).output()
    };
    let out = match metadata(true) {
        Ok(out) if out.status.success() => out,
        _ => metadata(false).map_err(|e| format!("cargo metadata: {e}"))?,
    };
    if !out.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let meta: serde_json::Value =
        serde_json::from_slice(&out.stdout).map_err(|e| format!("cargo metadata output: {e}"))?;
    let prover = meta["packages"]
        .as_array()
        .and_then(|p| p.iter().find(|p| p["name"] == "pico-prover"))
        .and_then(|p| p["manifest_path"].as_str())
        .ok_or("no pico-prover package")?;
    // <root>/sdk/prover/Cargo.toml
    let root = Path::new(prover)
        .ancestors()
        .nth(3)
        .ok_or("unexpected pico-prover path")?;
    if !root.join("gnark/sdk/main").is_dir() || !root.join("gnark/field-ffi/Cargo.toml").is_file() {
        return Err(format!(
            "no gnark/ next to pico-prover in {}",
            root.display()
        ));
    }
    let workspace = meta["workspace_root"].as_str().ok_or("no workspace_root")?;
    Ok((root.to_path_buf(), PathBuf::from(workspace)))
}
