//! Debugging aid: list declarations present in both exports whose canonical digests differ, for
//! example when a challenge does not match the public environment.
//! diffdecl <a.ndjson> <b.ndjson>
use pico_lean_statement::canon::{parse_export, Analysis};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ea = std::fs::read(&a[1]).unwrap();
    let eb = std::fs::read(&a[2]).unwrap();
    let pa = parse_export(&ea).unwrap();
    let aa = Analysis::new(&pa).unwrap();
    let pb = parse_export(&eb).unwrap();
    let ab = Analysis::new(&pb).unwrap();
    let mut n = 0;
    for i in 0..ab.keys.len() {
        if let Some(j) = aa.find_key(&ab.keys[i]) {
            if aa.decl_digests[j] != ab.decl_digests[i] {
                n += 1;
                if n <= 3 {
                    println!(
                        "decl differs: {} {:?} vs {:?}",
                        ab.names[i], aa.kinds[j], ab.kinds[i]
                    );
                    for (ef, k) in [(&pa, j), (&pb, i)] {
                        let (_, d) = ef.declars.get_index(k).unwrap();
                        if let nanoda_lib::env::Declar::Definition { info, val, hint } = d {
                            let ty = ef.with_pp(|pp| pp.pp_expr(info.ty));
                            let v = ef.with_pp(|pp| pp.pp_expr(*val));
                            println!("  hint {hint:?}\n  ty {ty}\n  val {v}");
                        }
                    }
                }
            } else if aa.unit_digest(j) != ab.unit_digest(i) && n < 20 {
                println!("unit differs: {}", ab.names[i]);
            }
        }
    }
    println!("total decl diffs: {n}");
}
