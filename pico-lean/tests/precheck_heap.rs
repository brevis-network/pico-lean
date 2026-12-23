use std::{fs, process::Command};

// Run the real child so the global heap model is isolated from the test harness.
#[test]
fn precheck_enforces_the_guest_heap_limit() {
    let dir = tempfile::tempdir().unwrap();
    let export = dir.path().join("export");
    fs::write(&export, [0u8; 4096]).unwrap();

    // Reading the export alone exceeds the limit, before decoding any inputs. The child takes the
    // checker as its last argument, and the limit holds whichever checker it is to run.
    for checker in ["nanoda", "both"] {
        let out = Command::new(env!("CARGO_BIN_EXE_pico-lean"))
            .arg("__precheck")
            .arg(&export)
            .arg(dir.path().join("request"))
            .arg(dir.path().join("witness"))
            .arg("1024")
            .arg(checker)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(75), "{checker}: {stderr}");
        assert!(
            stderr.contains("guest heap model ran out of memory"),
            "{checker}: {stderr}"
        );
    }
}
