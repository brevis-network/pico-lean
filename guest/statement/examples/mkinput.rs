//! Test driver: build the public tree, the guest input files and the expected committed
//! bytes, and run the same check natively for comparison.
//!
//! mkinput <pub.ndjson> <challenge.ndjson> <private.ndjson> <target> <out-dir>
//! writes out-dir/{salt.bin,request.bin,export.bin,witness.bin,expected.bin} and prints timings.
use pico_lean_statement::*;
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (pub_p, chal_p, priv_p, target, out) =
        (&a[1], &a[2], &a[3], &a[4], std::path::Path::new(&a[5]));
    std::fs::create_dir_all(out).unwrap();
    let t = Instant::now();
    let pub_export = std::fs::read(pub_p).unwrap();
    let env = pubenv::build_public_env_with(&pub_export, None, true).unwrap();
    let (tree, w) = (env.tree, env.whitelist);
    eprintln!(
        "tree: {} names, root {}, dropped_unsafe {}, unclean_units {}, missing_kernel_names {:?}, {:.1}s",
        tree.len(), hex(&tree.root()), env.stats.unsafe_records_dropped, env.stats.unclean_units.len(),
        env.stats.missing_kernel_names, t.elapsed().as_secs_f64()
    );
    drop(pub_export);
    let challenge = std::fs::read(chal_p).unwrap();
    let full = std::fs::read(priv_p).unwrap();
    // Negative cases may fail to prune (e.g. sorryAx is a public name); feed them whole.
    let (export, pruned_witness) = match pubenv::prune_for_guest(&full, &tree) {
        Ok(p) => (p.export, Some(p.witness)),
        Err(e) => {
            eprintln!("prune refused ({e}); using the full export");
            (full.clone(), None)
        }
    };
    eprintln!(
        "export: {} bytes, pruned to {} bytes",
        full.len(),
        export.len()
    );
    std::fs::write(out.join("export.ndjson"), &export).unwrap();
    drop(full);
    let vc = [0xc5u8; 32];
    let expected = PublicStatement::expected(&challenge, target, tree.root(), &w, vc).unwrap();
    std::fs::write(out.join("expected.bin"), expected.encode()).unwrap();
    let witness = match pruned_witness
        .ok_or(())
        .or_else(|_| build_witness(&tree, &export))
    {
        Ok(w) => w,
        Err(e) => {
            // Negative cases: claim any name found in the tree public anyway, so the guest
            // itself has to reject the export.
            eprintln!("host witness refused ({e}); building a lenient one for the guest");
            lenient_witness(&tree, &export)
        }
    };
    eprintln!(
        "witness: {} public, {} private names",
        witness.public.len(),
        witness.private.len()
    );
    let req = GuestRequest {
        target: target.clone(),
        axiom_whitelist: w,
        public_env_root: tree.root(),
        verifier_challenge: vc,
    };
    let els = guest_input_elements(&[0x5a; 32], &req, &export, &witness).unwrap();
    std::fs::write(out.join("salt.bin"), &els[0]).unwrap();
    std::fs::write(out.join("request.bin"), &els[1]).unwrap();
    std::fs::write(out.join("export.bin"), &els[2]).unwrap();
    std::fs::write(out.join("witness.bin"), &els[3]).unwrap();
    let t = Instant::now();
    let r = std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || check_export(&req, &export, &witness))
        .unwrap()
        .join();
    match r {
        Ok(Ok(s)) => eprintln!(
            "native check: OK in {:.3}s, committed == expected: {}",
            t.elapsed().as_secs_f64(),
            s.encode() == expected.encode()
        ),
        Ok(Err(e)) => eprintln!(
            "native check: REJECTED ({e}) in {:.3}s",
            t.elapsed().as_secs_f64()
        ),
        Err(_) => eprintln!("native check: PANIC in {:.3}s", t.elapsed().as_secs_f64()),
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn lenient_witness(tree: &PublicEnvTree, export: &[u8]) -> PublicWitness {
    let ef = canon::parse_export(export).unwrap();
    let a = canon::Analysis::new(&ef).unwrap();
    let mut w = PublicWitness {
        leaf_count: tree.len(),
        ..Default::default()
    };
    for &(s, e, _) in &a.units {
        let public = a.keys[s..e].iter().any(|k| tree.get(k).is_some());
        for k in a.keys[s..e].iter().cloned() {
            match (public, tree.membership(&k), tree.non_membership(&k)) {
                (true, Some(p), _) => w.public.push((k, p)),
                (_, _, Some(p)) => w.private.push((k, p)),
                (false, Some(p), None) => w.public.push((k, p)),
                _ => unreachable!(),
            }
        }
    }
    w
}
