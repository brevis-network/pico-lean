//! A declaration that one proof does not hold, whatever the cut: the hint that follows the
//! error on the terminal, and a prompt for an agent that rewrites the declaration's proof.

use std::path::Path;

/// The prompt's file, beside the private log that names the declaration.
pub const PROMPT: &str = "refused-declaration.md";

/// Write the prompt, with the declaration's name and the error filled in, beside `log` (the
/// private file that names the declaration), and give the hint for the terminal: paths only,
/// never the name. `None` where the prompt could not be written, so that no hint names a file
/// that is not there.
pub fn hint(log: &Path, name: &str, error: &str) -> Option<String> {
    let path = log.with_file_name(PROMPT);
    std::fs::write(&path, prompt(name, error)).ok()?;
    Some(format!(
        "hint: one declaration alone is larger than one proof holds. Its name is in {}.\n      \
         Rewrite that proof only, leaving its statement, name and axioms as they are; a prompt \
         for an AI agent\n      with the name and this error filled in is in {}.",
        log.display(),
        path.display()
    ))
}

/// The prompt for an agent working in the author's project. Private: it names the declaration.
pub fn prompt(name: &str, error: &str) -> String {
    format!(
        "pico-lean refused the declaration `{name}` because its proof term alone exceeds what \
         one zkVM proof can hold:\n\n    {error}\n\nRewrite its proof without changing its \
         statement, its name, or its axioms (only propext, Classical.choice and Quot.sound may \
         appear in `#print axioms`). Prefer, in this order: `generalize` unfolded constants \
         before `omega`/`linarith`; make `let`/`set` binders opaque where the proof never looks \
         inside them (`obtain`, or `set … with h; clear_value`); split the proof into `private` \
         lemmas, one per large algebraic step, so that the theorem only rewrites with them. Keep \
         every other declaration untouched. Verify with `lake build` and `#print axioms \
         {name}`, then run `pico-lean prove … --execute-only` again and confirm the declaration \
         no longer appears in refused-declaration.log and no leaf reports more than 100% of the \
         row limit.\n"
    )
}
