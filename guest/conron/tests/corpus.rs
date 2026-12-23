//! Checks over a directory of NDJSON exports. The directory is not part of the repository: an
//! export of Lean's `Init` alone is several hundred megabytes. To run them:
//!
//! ```text
//! PICO_LEAN_EXPORTS=<dir> cargo test --release -p pico-lean-conron --test corpus -- --ignored
//! ```
//!
//! Every `*.ndjson` file of the directory is used. If the directory has a file `expected.tsv`,
//! each of its lines `<file name><TAB><accept|refuse>` is also held against con-ron's verdict on
//! the whole file.

use pico_lean_conron::driver::host::{check_records, read_both, Input, PinList, Verdict};
use pico_lean_statement::encode_export;

fn exports() -> Vec<(String, Vec<u8>)> {
    let dir = std::env::var("PICO_LEAN_EXPORTS").expect("set PICO_LEAN_EXPORTS to a directory");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{dir}: {e}"))
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "ndjson"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no *.ndjson file in {dir}");
    files
        .into_iter()
        .map(|p| {
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read(&p).unwrap())
        })
        .collect()
}

/// con-ron's decoder of its embedded pin list recurses once per record of the list.
fn on_a_large_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

fn run(export: &[u8], pins: PinList) -> Result<Vec<Verdict>, String> {
    let export = export.to_vec();
    on_a_large_stack(move || check_records(Input::Ndjson(&export), pins).map(|(_, v)| v))
}

/// A read error without the position it names: con-ron's parser counts lines, the binary reader
/// records.
fn without_position<T>(r: Result<T, String>) -> Result<T, String> {
    r.map_err(|e| {
        e.rsplit_once(" (")
            .map_or(e.clone(), |(m, _)| m.to_string())
    })
}

/// The guest gives con-ron an empty pin list. On every record that declares none of the names
/// whose job reads the list, the verdict is the one con-ron gives with its embedded list; on the
/// others the empty list never accepts.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn the_empty_pin_list_changes_no_verdict_outside_the_gated_names() {
    for (file, export) in exports() {
        let (embedded, empty) = (
            run(&export, PinList::Embedded),
            run(&export, PinList::Empty),
        );
        let (embedded, empty) = match (embedded, empty) {
            (Ok(a), Ok(b)) => (a, b),
            // Not readable at all: the pin list plays no part.
            (a, b) => {
                assert_eq!(a.err(), b.err(), "{file}");
                continue;
            }
        };
        assert_eq!(embedded.len(), empty.len(), "{file}");
        let (mut gated, mut other) = (0, 0);
        for (a, b) in embedded.iter().zip(&empty) {
            assert_eq!((&a.name, a.gated), (&b.name, b.gated), "{file}");
            if b.gated {
                gated += 1;
                assert!(
                    b.declined(),
                    "{file}: {} with the empty list: {:?}",
                    b.name,
                    b.result
                );
            } else {
                other += 1;
                assert_eq!(a.result, b.result, "{file}: {}", a.name);
            }
        }
        println!("{file}: {other} records with the same verdict, {gated} gated records declined");
    }
}

/// The binary export read by this crate and the NDJSON export read by con-ron's own parser give
/// the same declaration records, field by field, and the same verdict for every record.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn the_binary_reader_agrees_with_conrons_parser() {
    for (file, export) in exports() {
        let Ok(bin) = encode_export(&export) else {
            println!("{file}: not encodable as a binary export, skipped");
            continue;
        };
        let (json, binary) = (export.clone(), bin.clone());
        let (records_json, records_bin) =
            on_a_large_stack(move || read_both(&json, &binary).unwrap());
        let (records_json, records_bin) = (
            without_position(records_json),
            without_position(records_bin),
        );
        assert_eq!(records_bin, records_json, "{file}");
        let from_json = without_position(run(&export, PinList::Empty));
        let from_bin = without_position(on_a_large_stack(move || {
            check_records(Input::Binary(&bin), PinList::Empty).map(|(_, v)| v)
        }));
        assert_eq!(from_bin, from_json, "{file}");
        println!(
            "{file}: {} records the same from both readers",
            records_json.map_or(0, |r| r.len())
        );
    }
}

/// con-ron's verdict on each whole file, with its embedded pin list, against `expected.tsv`.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS with an expected.tsv"]
fn whole_file_verdicts_match_the_expected_table() {
    let dir = std::env::var("PICO_LEAN_EXPORTS").expect("set PICO_LEAN_EXPORTS to a directory");
    let table = std::fs::read_to_string(format!("{dir}/expected.tsv")).expect("expected.tsv");
    let mut wrong = Vec::new();
    let mut n = 0;
    for line in table
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        let (file, want) = line.split_once('\t').expect("<file><TAB><accept|refuse>");
        assert!(matches!(want, "accept" | "refuse"), "{line}");
        let export =
            std::fs::read(format!("{dir}/{file}")).unwrap_or_else(|e| panic!("{file}: {e}"));
        let accepted = match run(&export, PinList::Embedded) {
            Ok(verdicts) => verdicts.iter().all(|v| v.result.is_ok()),
            Err(_) => false,
        };
        n += 1;
        if accepted != (want == "accept") {
            wrong.push(format!("{file}: expected {want}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {n} differ: {wrong:#?}",
        wrong.len()
    );
    println!("{n} files as expected");
}
