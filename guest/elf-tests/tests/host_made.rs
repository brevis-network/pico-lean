//! The ELFs on the inputs `pico-lean` itself makes for a proof in several parts.
//!
//! `PICO_LEAN_SPLIT_OUT` holds the `--out` directories of finished
//! `pico-lean prove --split always --execute-only` runs, separated by `:`. Such a run cuts the
//! proof, checks every leaf and the aggregator natively, and leaves under `private/split/` each
//! leaf's four inputs with the record its native check returned, and the aggregator's request.
//! Here the leaf ELF must commit each of those records, and the aggregator ELF the statement of
//! `public/committed.bin`, with a chain of claims that is the fold of the leaf ELF's own runs.
//! The test is skipped when the variable is not set.

mod common;

use std::path::Path;

use common::*;
use pico_lean_elf_tests::{emulate, fold_claims, host::leaf_main, sha256};
use pico_lean_statement::{decode_agg_request, Claim};

fn read(path: &Path) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

#[test]
fn the_elfs_on_the_inputs_of_a_split_run() {
    let Some((outs, _)) = given_runs() else {
        return;
    };
    let elfs = elfs();
    for out in outs {
        let split = out.join("private/split");
        if !split.join("agg-request.bin").is_file() {
            continue;
        }
        let statement = read(&out.join("public/committed.bin"));

        // Every leaf the run left: its inputs through the leaf ELF, against the record of the
        // run's own native check. By salt, what each leaf ELF run committed.
        let mut dirs: Vec<_> = std::fs::read_dir(&split)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.join("record.bin").is_file())
            .collect();
        dirs.sort();
        let runs = in_parallel(&dirs, |dir| {
            let inputs: Vec<Vec<u8>> = ["salt.bin", "request.bin", "export.bin", "witness.bin"]
                .iter()
                .map(|name| read(&dir.join(name)))
                .collect();
            let run = emulate(&elfs.leaf, &inputs)
                .unwrap_or_else(|e| panic!("{}: the leaf ELF: {e:?}", dir.display()));
            assert_eq!(
                run.committed,
                read(&dir.join("record.bin")),
                "{}",
                dir.display()
            );
            assert_eq!(
                run.committed,
                leaf_main(&inputs).unwrap(),
                "{}",
                dir.display()
            );
            assert_eq!(run.deferred_digest, [0; 8]);
            (inputs[0].clone(), run)
        });

        // The aggregator ELF on the run's request.
        let bytes = read(&split.join("agg-request.bin"));
        let request = decode_agg_request(&bytes).unwrap();
        let run = emulate(&elfs.agg, &[bytes]).expect("the aggregator ELF accepts");
        assert_eq!(run.committed, statement, "{}: the statement", out.display());
        let claims: Vec<Claim> = request
            .leaves
            .iter()
            .map(|leaf| {
                let (_, leaf_run) = runs
                    .iter()
                    .find(|(salt, _)| salt[..] == leaf.salt)
                    .expect("the leaf of the request, among the run's leaves");
                Claim {
                    leaf_id: elfs.leaf_id,
                    record_digest: sha256(&leaf_run.committed),
                }
            })
            .collect();
        assert_eq!(
            run.deferred_digest,
            fold_claims(&claims),
            "{}",
            out.display()
        );

        let work = request.work();
        eprintln!(
            "{}: {} leaf run(s) of the split, {} in the request; the aggregator ELF {} cycles \
             for {} list entries, {} bytes hashed, a request of {} bytes",
            out.display(),
            runs.len(),
            claims.len(),
            run.cycles,
            work.entries(),
            work.bytes_hashed(),
            work.request_bytes
        );
        for (dir, (_, leaf_run)) in dirs.iter().zip(&runs) {
            eprintln!(
                "  {}: the leaf ELF {} cycles in {} chunk(s)",
                dir.file_name().unwrap().to_string_lossy(),
                leaf_run.cycles,
                leaf_run.chunks
            );
        }
    }
}
