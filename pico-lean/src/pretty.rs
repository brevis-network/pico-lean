//! The target's type as nanoda pretty-prints it, so a verifier sees what was proved (from the
//! verifier's own Challenge export, never from the prover).

use anyhow::{Context, Result};

use crate::stmt;

pub fn target_type(export: &[u8], target: &str) -> Result<String> {
    let ef = stmt::parse_export(export)?;
    // Look the target up by its structured name key, the same lookup the statement digest uses.
    let a = stmt::canon::Analysis::new(&ef)?;
    let i = a
        .find_key(&stmt::name_key_of_str(target))
        .with_context(|| format!("`{target}` is not in the challenge export"))?;
    let (_, d) = ef.declars.get_index(i).context("declaration index")?;
    let ty = d.info().ty;
    Ok(ef.with_pp(|pp| pp.pp_expr(ty)))
}
