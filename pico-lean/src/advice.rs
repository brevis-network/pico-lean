//! What a refused run tells its user to do next.
//!
//! `prove`, `prove-leaf` and `aggregate` end a refused run with `error: ...`, and after it with
//! up to three lines: what to do, where the guide has the case, and, where a prompt for a coding
//! agent applies, where this run wrote it. [`Kind`] is the one table of the kinds of refusal. A
//! site that knows the kind of the error it raises wraps the error in a [`Refusal`]; an error
//! without one is [`Kind::Other`].
//!
//! Nothing here reads the private proof. The kind of a rule the checker refused a proof by is
//! taken from the last line of the check's own log, and only as one of the fixed sentences
//! below: no name of a private declaration and no source text reaches the terminal. The prompt
//! is a private file, like the log that names the declaration a check stopped at, and names
//! that declaration where the tool knows it; `pico-lean prompt` prints it when its user asks.

use std::path::{Path, PathBuf};

use anyhow::{bail, Context, Result};

use crate::{
    layout::{Earlier, Layout},
    prove::ProveArgs,
};

/// The guide's section on refusals, as the `guide:` line gives it. `tests::the_guide_line` holds
/// the section's number, its title and the link's anchor to the heading in `PROVING.md`.
pub const GUIDE: &str = "PROVING.md, section 6, \"When `prove` stops\": \
    https://github.com/brevis-network/pico-lean/blob/main/PROVING.md#6-when-prove-stops";

/// The file under `<OUT>/private` that holds the prompt of the last refused `prove`.
pub const PROMPT_FILE: &str = "agent-prompt.txt";

/// The file under `<OUT>/private` that names the declaration a check stopped at.
pub const REFUSED_DECLARATION: &str = "refused-declaration.log";

macro_rules! kinds {
    ($($(#[$doc:meta])* $name:ident,)*) => {
        /// The kinds of refusal that `prove`, `prove-leaf` and `aggregate` tell apart.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Kind {
            $($(#[$doc])* $name,)*
        }

        impl Kind {
            /// Every kind, in the order of the guide's table.
            const ALL: &'static [Kind] = &[$(Kind::$name,)*];
        }
    };
}

kinds! {
    /// Lean does not accept the proof file.
    ProofBuild,
    /// Lean does not accept the Challenge, or a module named with `--public-module`.
    PublicBuild,
    /// Lake does not build the Challenge or the proof file as the module of this project that
    /// its path stands for.
    NotItsModule,
    /// A file imports a module that no package of the workspace declares.
    UndeclaredModule,
    /// A library directory of the workspace has an entry under a root name of the toolchain's
    /// own library.
    ToolchainName,
    /// The repository of a git dependency, or the project's own, carries compiled files.
    CompiledInRepository,
    /// A git dependency's checkout is not what its repository has at the pinned revision.
    DependencyChanged,
    /// Lake uses a package that `lake-manifest.json` does not account for.
    UnpinnedPackage,
    /// The lakefile and `lake-manifest.json` name different sources for a dependency, or the
    /// manifest pins another commit than it says was asked for.
    ManifestOutOfDate,
    /// In a run with `--from-source`, a package asks Lake for a prebuilt archive of its build.
    PrebuiltArchive,
    /// The Challenge declares no theorem of the name given as `--theorem`.
    TheoremNotInChallenge,
    /// The project pins another toolchain than the one accepted.
    Toolchain,
    /// The proof is accepted, for another statement than the Challenge's.
    OtherStatement,
    /// The proof, or something it uses, contains `sorry`.
    Sorry,
    /// The proof uses an axiom the checker does not allow.
    Axiom,
    /// The proof file has no theorem of the name given as `--theorem`.
    TargetNotInProof,
    /// A private inductive type in a shape the checker does not take.
    InductiveShape,
    /// Another rule of the checker, which the check's log gives.
    CheckerRule,
    /// The checker does not accept one declaration, although Lean does.
    DeclarationRefused,
    /// In a proof made in several parts, a proof unfolds the proof of an earlier private
    /// theorem.
    UnfoldsPrivateTheorem,
    /// The check of one declaration needs more than the guest's whole heap.
    OneDeclarationHeap,
    /// In a proof made in several parts, one declaration alone is over a leaf's heap or over
    /// the global rows of one proof.
    OneDeclarationLeaf,
    /// One run does not hold the proof, where one run was asked for.
    OneRunOnly,
    /// One run did not hold the proof it was chosen for: Pico's bound on the global rows of
    /// one proof was met while the run was proved.
    RowsOverOneRun,
    /// The native check ran longer than its limit.
    Timeout,
    /// The directory holds leaf proofs of an earlier run.
    LeafProofsKept,
    /// Another `pico-lean` works on the directory.
    Locked,
    /// The guest refused its input, or Pico did not make the proof.
    GuestOrProver,
    /// A card ran out of memory while Pico set up or proved on it.
    CardMemory,
    /// Pico's proving on the cards failed for another reason.
    CardsFailed,
    /// Pico does not start proving with these cards, this host's memory or these settings.
    CardsRefused,
    /// The guest committed its digests in a way Pico cannot prove.
    GuestCommits,
    /// The proof was made, and what came after it failed: the proof is kept.
    ProofKept,
    /// The command line, the environment or the build of this binary rules the run out.
    Usage,
    /// Any other error.
    Other,
}

impl Kind {
    /// The sentence after `what to do:`. `None` where the refusal's own words say it already,
    /// and for the two kinds without a case of their own. `named`: a private file says what was
    /// refused; without one, a kind whose sentence points at a declaration cannot.
    pub fn what_to_do(self, named: bool) -> Option<&'static str> {
        Some(match self {
            Kind::ProofBuild => {
                "run `lake build` in the project and fix what Lean reports in the proof file"
            }
            Kind::PublicBuild => {
                "fix what Lean reports above, in the Challenge or in a module named with \
                 --public-module, until `lake build` accepts it"
            }
            Kind::NotItsModule => {
                "make the file a module of a library of this project, under the module name \
                 its path from the project root gives: name that module in the `roots` of a \
                 `lean_lib` of the project's lakefile, as `MyProject.Challenge` for \
                 `MyProject/Challenge.lean`"
            }
            Kind::UndeclaredModule => {
                "declare that module in a library of the package that has its source, so that \
                 Lake builds it, or remove the import"
            }
            Kind::ToolchainName => {
                "remove what is named above, and with it what Lake compiled while it was \
                 there, which Lake would not compile again by itself: `lake clean` removes \
                 the build directory of every package of the workspace (fetch a downloaded \
                 cache again after it); where Lake's artifact cache is, or was, on for the \
                 workspace, those builds are in it as well, and `lake cache clean` removes \
                 them: it empties Lake's whole cache on this machine, which other projects \
                 share and fill again as they are built; if a package of the workspace \
                 builds what is named, give that package's modules another root name"
            }
            Kind::CompiledInRepository => {
                "for a dependency, require a revision of it whose repository tracks no file \
                 under `.lake`, no `.olean` file and no `.ltar` file, and run `lake update`; \
                 for the project itself, take the files named above out of its repository \
                 (`git rm --cached <file>`) and delete them, wherever in the project they are"
            }
            Kind::DependencyChanged => {
                "restore the checkout of that dependency (`git status` in the directory named \
                 above shows what differs; a mark that keeps git from comparing a file is \
                 removed with `git update-index --no-assume-unchanged <file>` and with `git \
                 update-index --no-skip-worktree <file>`), or commit the change, push it and \
                 pin the new revision with `lake update`"
            }
            Kind::UnpinnedPackage => {
                "have Lake load every package as `lake-manifest.json` pins it: delete \
                 `.lake/package-overrides.json` if it is named above, require a package \
                 that is to come from a directory with `path` in the lakefile, so that the \
                 manifest says so, and run `lake update` where the manifest has no entry \
                 for a package"
            }
            Kind::ManifestOutOfDate => {
                "make the two say the same: put back in the lakefile, or in the manifest, what \
                 was agreed on, or run `lake update <the dependency>`, which has the manifest \
                 follow the lakefile, and read the `url` and the `rev` it then pins"
            }
            Kind::PrebuiltArchive => {
                "that package cannot be compiled from its sources in a run with \
                 `--from-source` while its lakefile asks for its prebuilt archive: use a \
                 revision of it that does not, or leave `--from-source` away and take the \
                 compiled files Lake fetches for the workspace on trust"
            }
            Kind::TheoremNotInChallenge => {
                "give --theorem the full name, namespaces included, of a theorem the Challenge \
                 declares"
            }
            Kind::OtherStatement => {
                "state the theorem in the proof file exactly as the Challenge does, and move a \
                 definition both files need into one module both import"
            }
            Kind::Sorry => {
                "the proof, or a declaration it uses, contains `sorry`: finish that proof"
            }
            Kind::Axiom => {
                "the proof uses an axiom the checker does not allow, as `native_decide` or an \
                 `axiom` of its own brings in: prove that step without it"
            }
            Kind::TargetNotInProof => {
                "the proof file has no theorem of the name given as --theorem: prove it there \
                 under the same full name as in the Challenge"
            }
            Kind::InductiveShape => {
                "the proof declares an inductive type in a shape the checker does not take: \
                 write it without a `let` or an applied lambda over the type itself, and \
                 without the type inside its own index"
            }
            Kind::CheckerRule => {
                "read the rule that the log named above ends with, and change the proof to \
                 keep it"
            }
            Kind::DeclarationRefused => {
                "the checker does not accept one declaration that Lean accepts: rewrite it, or \
                 name its module with --public-module if it may be public"
            }
            Kind::OneDeclarationHeap if !named => {
                "this run could not name the declaration: rewrite the heaviest private proof \
                 only, leaving its statement, its name and its axioms as they are, or name its \
                 module with --public-module"
            }
            Kind::OneDeclarationHeap => {
                "rewrite the proof of that declaration only, leaving its statement, its name \
                 and its axioms as they are"
            }
            Kind::OneDeclarationLeaf => {
                "rewrite the proof of that declaration only, leaving its statement, its name \
                 and its axioms as they are, so that it is cheaper to check or is several \
                 lemmas; or name its module with --public-module if it may be public"
            }
            Kind::RowsOverOneRun => {
                "prove it in several parts: run the command again with `--split always`, in \
                 place of `--split never` where it has that, and without `--skip-precheck`, \
                 `--elf` and `--checker`, which a proof in several parts does not take"
            }
            // Where the run left nothing in its log, the refusal's own words are the answer.
            Kind::GuestOrProver if !named => return None,
            Kind::GuestOrProver => "read the log named above for the reason",
            Kind::CardMemory => {
                "leave out of `CUDA_VISIBLE_DEVICES` the cards another process holds, in part or \
                 whole (`nvidia-smi` shows them), or prove on a card with more memory, and run \
                 the command again; after a `prove` that kept leaf proofs, `pico-lean \
                 prove-leaf` and then `pico-lean aggregate` go on from them"
            }
            Kind::CardsFailed => {
                "run the command again, with the cards another process holds left out of \
                 `CUDA_VISIBLE_DEVICES` (`nvidia-smi` shows them); if it fails again on cards \
                 that nothing else uses, the run's private log has what Pico said; after a \
                 `prove` that kept leaf proofs, `pico-lean prove-leaf` and then `pico-lean \
                 aggregate` go on from them"
            }
            Kind::GuestCommits => {
                "end the guest given with --elf through `pico-sdk`'s halt, which commits each \
                 digest once and whole, as the guests built into pico-lean do"
            }
            Kind::Toolchain
            | Kind::UnfoldsPrivateTheorem
            | Kind::OneRunOnly
            | Kind::Timeout
            | Kind::LeafProofsKept
            | Kind::Locked
            | Kind::CardsRefused
            | Kind::ProofKept
            | Kind::Usage
            | Kind::Other => return None,
        })
    }

    /// Whether the refusal ends with the `guide:` line. A run that its command line, its
    /// environment or the build of the binary rules out does not: its message is the whole
    /// answer.
    pub fn in_guide(self) -> bool {
        self != Kind::Usage
    }

    /// Words of the guide's section on refusals that stand where it treats this kind: the row
    /// of its table, or for [`Kind::Other`] the paragraph after it. A test holds `PROVING.md`
    /// to them. `None` for a kind the guide does not treat.
    #[cfg(test)]
    fn in_the_guide_as(self) -> Option<&'static str> {
        Some(match self {
            Kind::ProofBuild | Kind::PublicBuild => "| `` `lake build …` failed `` |",
            Kind::NotItsModule => "| `` `…` is a module of no library of this project ``",
            Kind::UndeclaredModule => "is imported, and Lake names no compiled file for it`` |",
            Kind::ToolchainName => "of the toolchain's own library`` |",
            Kind::CompiledInRepository => {
                "| ``the dependency `…` carries compiled files in its repository``"
            }
            Kind::DependencyChanged => "| ``the dependency `…` has local changes: …``",
            Kind::UnpinnedPackage => "is of no package that `lake-manifest.json` pins`` |",
            Kind::ManifestOutOfDate => {
                "| ``the lakefile and `lake-manifest.json` name different sources for the \
                 dependency `…`"
            }
            Kind::PrebuiltArchive => {
                "| ``--from-source: Lake was about to unpack a prebuilt archive …`` |"
            }
            Kind::TheoremNotInChallenge => "| `challenge: policy: declaration … not found` |",
            Kind::Toolchain => "| ``lean-toolchain pins `…`, but pico-lean supports only",
            Kind::OtherStatement => {
                "| `native precheck accepted the proof, but for a different statement than the \
                 challenge's` |"
            }
            Kind::Sorry => "| `the private export cannot be split for the guest;",
            Kind::Axiom | Kind::TargetNotInProof | Kind::InductiveShape | Kind::CheckerRule => {
                "| `native precheck rejected the proof (exit status: 1);"
            }
            Kind::DeclarationRefused => "| `native precheck rejected the proof (exit status: 101)`",
            Kind::UnfoldsPrivateTheorem => "| the same, then `Why: …`,",
            Kind::OneDeclarationHeap => {
                "| `the guest would run out of heap on one declaration alone: …`"
            }
            Kind::OneDeclarationLeaf => "| `one private declaration alone needs more than",
            Kind::OneRunOnly => "`one run does not hold this proof: …`",
            Kind::RowsOverOneRun => {
                "| `one run does not hold this proof: the run's chunks hold too many"
            }
            Kind::Timeout => "| `native precheck timed out after 1800 s and was stopped` |",
            Kind::LeafProofsKept => "holds the proof of … leaf(s) from an earlier run `` |",
            Kind::Locked => "| `another pico-lean is working on this output directory` |",
            Kind::GuestOrProver => "| `the guest rejected the input or proving failed: …",
            Kind::CardMemory => "| an error with `a card ran out of memory: …` in it |",
            Kind::CardsFailed => "| an error with `GPU proving failed: GPU proving failed: …`",
            Kind::CardsRefused => "| an error with `GPU proving failed: …` in it once",
            Kind::GuestCommits => {
                "| an error with `the guest's commits cannot be proved: …` in it |"
            }
            Kind::ProofKept => "then `The proof itself was made, and is kept in",
            Kind::Other => "**Any other refusal**",
            Kind::Usage => return None,
        })
    }

    /// The prompt for a coding agent that goes with this kind.
    pub fn prompt(self) -> Option<Prompt> {
        match self {
            Kind::UnfoldsPrivateTheorem => Some(Prompt::Unfold),
            Kind::OneDeclarationHeap | Kind::OneDeclarationLeaf => Some(Prompt::TooLarge),
            Kind::Axiom | Kind::InductiveShape | Kind::CheckerRule | Kind::DeclarationRefused => {
                Some(Prompt::CheckerRule)
            }
            _ => None,
        }
    }

    /// `e` as a refusal of this kind. An error that has a kind keeps it: the site closest to
    /// the cause knows best.
    pub fn of(self, e: anyhow::Error) -> anyhow::Error {
        self.wrap(e, None, None)
    }

    /// [`Kind::of`], with the private file that says what was refused: what a prompt tells
    /// its reader to open.
    pub fn naming(self, e: anyhow::Error, file: &Path) -> anyhow::Error {
        self.wrap(e, Some(file.to_path_buf()), None)
    }

    /// [`Kind::naming`], with the name of the declaration the file holds. The name goes into
    /// the prompt, which is private, and nowhere else.
    pub fn of_declaration(self, e: anyhow::Error, file: &Path, name: &str) -> anyhow::Error {
        self.wrap(e, Some(file.to_path_buf()), Some(name.to_string()))
    }

    fn wrap(
        self,
        e: anyhow::Error,
        named: Option<PathBuf>,
        declaration: Option<String>,
    ) -> anyhow::Error {
        if e.downcast_ref::<Refusal>().is_some() {
            return e;
        }
        anyhow::Error::new(Refusal {
            kind: self,
            text: format!("{e:#}"),
            named,
            declaration,
            prompt: None,
            earlier: Vec::new(),
        })
    }
}

/// An error of a known kind. It prints as the error it was made from.
pub struct Refusal {
    pub kind: Kind,
    /// The error as it is printed after `error: `.
    text: String,
    /// The private file that says what was refused.
    named: Option<PathBuf>,
    /// The declaration that file names. Private: it is never printed, and written only into
    /// the prompt.
    declaration: Option<String>,
    /// The prompt this run wrote, and the output directory it is under.
    prompt: Option<(PathBuf, PathBuf)>,
    /// What is said of the proof an earlier run left in `public/`: where it is, if this run
    /// moved it before it failed, or that it is still there and is not this run's.
    earlier: Vec<String>,
}

impl Refusal {
    /// [`Kind::what_to_do`] for this refusal: with a file that says what was refused, or
    /// without one.
    fn what_to_do(&self) -> Option<&'static str> {
        self.kind.what_to_do(self.named.is_some())
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

/// Without the declaration's name: the debug form of an error can reach a terminal.
impl std::fmt::Debug for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Refusal")
            .field("kind", &self.kind)
            .field("text", &self.text)
            .finish_non_exhaustive()
    }
}

impl std::error::Error for Refusal {}

/// [`Kind::of`] on the error of a result.
pub trait RefusedAs<T> {
    fn refused_as(self, kind: Kind) -> Result<T>;
}

impl<T> RefusedAs<T> for Result<T> {
    fn refused_as(self, kind: Kind) -> Result<T> {
        self.map_err(|e| kind.of(e))
    }
}

/// The kind of `e`.
pub fn kind_of(e: &anyhow::Error) -> Kind {
    e.downcast_ref::<Refusal>().map_or(Kind::Other, |r| r.kind)
}

// The texts below are Pico's, at the revision `pico-lean/Cargo.toml` pins, and an error is told by
// them: when the pin moves, hold them again to the messages of `ProveError` and `EmbedError` there.
// `tests::a_card_out_of_memory_is_told_from_other_failures` has one of each kind.

/// How an error says that a card ran out of memory: Pico's own words for it.
const CARD_MEMORY: &str = "a card ran out of memory";
/// How one says that its GPU pipeline has ended with an error or did not start.
const NO_GPU_PROOF: &str = "GPU proving failed: ";
/// How one says that the cards failed for another reason than their memory: while they were set up
/// or proved (the pipeline's own message begins as [`NO_GPU_PROOF`] does), after they had proved,
/// on a card that another process holds for itself, or in this process before, after which Pico
/// proves nothing more on them there. What has [`NO_GPU_PROOF`] and none of these is a pipeline
/// that did not start, and its text is the reason: no usable card, one that is too small, more
/// history slots than the host's memory takes, or a setting.
const CARDS_FAILED: [&str; 7] = [
    "GPU proving failed: GPU proving failed: ",
    "GPU proving failed: the pipeline produced no root proof",
    "GPU proving failed: cannot decode the root ",
    "exported without its vk",
    "cannot bind card 0",
    "DevicesUnavailable",
    "a previous GPU prove failed",
];
/// How one says that the guest's commits are of a kind no proof takes.
const GUEST_COMMITS: &str = "the guest's commits cannot be proved: ";

/// `e`, an error of Pico's prover or of a child that ran it, as a refusal of the kind its words
/// give: a card that ran out of memory, which the error then says, cards that failed otherwise, a
/// pipeline that did not start, or commits that cannot be proved. Any other error comes back as it
/// is, and so does a pipeline that ran and could not have memory of the host, which is no failure
/// of a card.
pub fn of_the_prover(e: anyhow::Error) -> anyhow::Error {
    let said = format!("{e:#}");
    let memory = allocation_failed(&said);
    if said.contains(CARD_MEMORY) {
        Kind::CardMemory.of(e)
    } else if memory == Some(Memory::Card) {
        Kind::CardMemory.of(anyhow::anyhow!("{CARD_MEMORY}: {said}"))
    } else if said.contains(GUEST_COMMITS) {
        Kind::GuestCommits.of(e)
    } else if CARDS_FAILED.iter().any(|words| said.contains(words)) {
        match memory {
            Some(Memory::Host) => e,
            _ => Kind::CardsFailed.of(e),
        }
    } else if said.contains(NO_GPU_PROOF) {
        Kind::CardsRefused.of(e)
    } else {
        e
    }
}

/// Whose memory an allocation that failed was of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Memory {
    Card,
    Host,
}

/// Whether `said` is an allocation that failed, as CUDA and Pico's card library word it: the
/// status's name, its text, or its number, 2, which the library gives negated. Memory of the host
/// that CUDA pins fails with the same status, and its messages name the host, or the history slot
/// it was for.
fn allocation_failed(said: &str) -> Option<Memory> {
    const NUMBER: &str = "gpu_api::Error #-2";
    let by_number = said
        .match_indices(NUMBER)
        .any(|(at, _)| !said[at + NUMBER.len()..].starts_with(|c: char| c.is_ascii_digit()));
    let failed =
        by_number || said.contains("ErrorMemoryAllocation") || said.contains("out of memory");
    let of_the_host = ["host", "Host", "pinned", "for a history slot"]
        .iter()
        .any(|words| said.contains(words));
    failed.then_some(if of_the_host {
        Memory::Host
    } else {
        Memory::Card
    })
}

/// `e` as a child of this program hands it to the parent that waits for it, in a private file: its
/// text, its kind, and the private file it names. [`error_of_the_child`] reads it back.
pub fn error_for_the_parent(e: &anyhow::Error) -> Vec<u8> {
    let named = e.downcast_ref::<Refusal>().and_then(|r| r.named.as_ref());
    serde_json::json!({
        "kind": format!("{:?}", kind_of(e)),
        "text": format!("{e:#}"),
        "named": named.map(|file| file.to_string_lossy()),
    })
    .to_string()
    .into_bytes()
}

/// The error a child handed over ([`error_for_the_parent`]); `None` for bytes that are none.
pub fn error_of_the_child(said: &[u8]) -> Option<anyhow::Error> {
    let said: serde_json::Value = serde_json::from_slice(said).ok()?;
    let text = anyhow::anyhow!("{}", said["text"].as_str()?);
    let kind = said["kind"].as_str()?;
    let kind = *Kind::ALL.iter().find(|k| format!("{k:?}") == kind)?;
    Some(match said["named"].as_str() {
        Some(file) => kind.naming(text, Path::new(file)),
        None => kind.of(text),
    })
}

/// The lines a refused `prove`, `prove-leaf` or `aggregate` prints after `error: ...`.
pub fn lines(e: &anyhow::Error) -> Vec<String> {
    let kind = kind_of(e);
    let refusal = e.downcast_ref::<Refusal>();
    let mut lines = Vec::new();
    if let Some(what) = refusal.and_then(Refusal::what_to_do) {
        lines.push(format!("what to do: {what}"));
    }
    if kind.in_guide() {
        lines.push(format!("guide: {GUIDE}"));
    }
    let prompt = refusal.and_then(|r| r.prompt.as_ref());
    if let Some((file, out)) = prompt {
        lines.push(format!(
            "prompt: {} holds a prompt for a coding agent, filled in for this project; \
             `pico-lean prompt {}` prints it",
            file.display(),
            shell_word(&out.to_string_lossy())
        ));
    }
    for earlier in refusal.map_or(&[][..], |r| &r.earlier) {
        lines.push(format!("earlier proof: {earlier}"));
    }
    lines
}

/// The kind of a proof that a native check ended on with its own error, from the log of the
/// check, whose last `error: ` line is that error. A rule of the checker is a `policy` error,
/// and three rules have a kind of their own. Only the kind leaves this function.
pub fn kind_of_rule(log: &Path) -> Kind {
    let text = std::fs::read_to_string(log).unwrap_or_default();
    let error = text
        .lines()
        .rev()
        .find_map(|line| line.strip_prefix("error: "));
    match error.and_then(|error| error.strip_prefix("policy: ")) {
        Some("private axiom" | "axiom outside the whitelist") => Kind::Axiom,
        Some("target not found") => Kind::TargetNotInProof,
        Some(rule) if rule.starts_with("inductive block not in Lean's staged form") => {
            Kind::InductiveShape
        }
        Some(_) => Kind::CheckerRule,
        None => Kind::Other,
    }
}

/// The three prompts for a coding agent. Their text is in `pico-lean/prompts/`, and
/// `PROVING.md` shows the same text: `tests::the_guide_shows_the_prompts` compares them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prompt {
    /// A proof unfolds the proof of an earlier private theorem, in a proof made in several
    /// parts.
    Unfold,
    /// One declaration is too large to check by itself.
    TooLarge,
    /// The checker's rules: what it accepts less than Lean does.
    CheckerRule,
}

impl Prompt {
    #[cfg(test)]
    const ALL: [Prompt; 3] = [Prompt::Unfold, Prompt::TooLarge, Prompt::CheckerRule];

    /// The prompt with its placeholders, as the guide shows it.
    pub fn template(self) -> &'static str {
        match self {
            Prompt::Unfold => include_str!("../prompts/unfold.txt"),
            Prompt::TooLarge => include_str!("../prompts/too-large.txt"),
            Prompt::CheckerRule => include_str!("../prompts/checker-rule.txt"),
        }
    }

    /// The prompt filled in for the refused command `asked`: `named` is the private file that
    /// says what was refused, `declaration` the name it holds, where the tool knows it, and
    /// `said` the lines the refusal printed.
    fn filled(self, asked: &Asked, named: &Path, declaration: Option<&str>, said: &str) -> String {
        let mut options = asked.options.clone();
        // The first prompt's dry run is `--split always`, which its text has.
        if self != Prompt::Unfold {
            options.extend(asked.split.iter().cloned());
        }
        let options = if options.is_empty() {
            String::new()
        } else {
            format!(" {}", options.join(" "))
        };
        let path = |p: &Path| shell_word(&p.to_string_lossy());
        // A line of its own, which a prompt without a name does not have.
        let declaration = declaration.map_or(String::new(), |name| {
            format!("The declaration pico-lean stopped at: `{name}`\n")
        });
        let values: [(&str, String); 9] = [
            ("<Declaration>\n", declaration),
            (" <Options>", options),
            ("<Dir>", path(&asked.dir)),
            ("<ProofFile>", path(&asked.proof)),
            ("<Name>", shell_word(&asked.theorem)),
            ("<Challenge>", path(&asked.challenge)),
            ("<OUT>", path(&asked.out)),
            ("<LogFile>", path(named)),
            ("<Refusal>", said.to_string()),
        ];
        // One pass over the template: a value is never read for placeholders.
        let mut rest = self.template();
        let mut filled = String::with_capacity(rest.len() + 512);
        'text: while !rest.is_empty() {
            for (placeholder, value) in &values {
                if let Some(after) = rest.strip_prefix(placeholder) {
                    filled.push_str(value);
                    rest = after;
                    continue 'text;
                }
            }
            let c = rest.chars().next().expect("not empty");
            filled.push(c);
            rest = &rest[c.len_utf8()..];
        }
        filled
    }
}

/// The placeholders of the prompts: what [`Prompt::filled`] replaces.
#[cfg(test)]
const PLACEHOLDERS: [&str; 9] = [
    "<Declaration>",
    "<Options>",
    "<Dir>",
    "<ProofFile>",
    "<Name>",
    "<Challenge>",
    "<OUT>",
    "<LogFile>",
    "<Refusal>",
];

/// A refused `prove` command, as far as a prompt repeats it: where it was run, what it was
/// given, and the options a dry run of the same proof needs.
pub struct Asked {
    dir: PathBuf,
    proof: PathBuf,
    theorem: String,
    challenge: PathBuf,
    out: PathBuf,
    /// Options of the command, as shell words, without `--split`.
    options: Vec<String>,
    /// `--split`, where it was given.
    split: Vec<String>,
}

impl Asked {
    /// `None` for a command that names no proof file: there is no Lean code to change.
    pub fn of(a: &ProveArgs) -> Option<Self> {
        let proof = a.file.clone().filter(|_| a.export.is_none())?;
        let dir = std::env::current_dir().ok()?;
        let mut options: Vec<String> = Vec::new();
        let mut option = |name: &str, value: Option<String>| {
            options.push(name.to_string());
            options.extend(value.map(|v| shell_word(&v)));
        };
        let path = |p: &PathBuf| Some(p.to_string_lossy().into_owned());
        if let Some(project) = &a.project {
            option("--project", path(project));
        }
        for module in &a.env_args.public_modules {
            option("--public-module", Some(module.clone()));
        }
        if a.checker != crate::checker::Checker::Nanoda {
            option("--checker", Some(a.checker.name().to_string()));
        }
        if let Some(elf) = &a.elf {
            option("--elf", path(elf));
        }
        if let Some(cycles) = a.split_cycles {
            option("--split-cycles", Some(cycles.to_string()));
        }
        if let Some(mib) = a.split_heap_mib {
            option("--split-heap-mib", Some(mib.to_string()));
        }
        if a.precheck_timeout.get() != DEFAULT_PRECHECK_TIMEOUT {
            option("--precheck-timeout", Some(a.precheck_timeout.to_string()));
        }
        if a.ignore_heap_estimate {
            option("--ignore-heap-estimate", None);
        }
        if let Some(log2) = a.chunk_size_log2 {
            option("--chunk-size-log2", Some(log2.to_string()));
        }
        if let Some(threads) = a.threads {
            option("--threads", Some(threads.to_string()));
        }
        if a.gpu {
            option("--gpu", None);
        }
        let split = a.split.map_or(Vec::new(), |mode| {
            let mode = match mode {
                crate::prove::SplitMode::Auto => "auto",
                crate::prove::SplitMode::Never => "never",
                crate::prove::SplitMode::Always => "always",
            };
            vec!["--split".to_string(), mode.to_string()]
        });
        Some(Asked {
            dir,
            proof,
            theorem: a.theorem.clone(),
            challenge: a.challenge.clone(),
            out: a.out.clone(),
            options,
            split,
        })
    }
}

/// The default of `--precheck-timeout`, in seconds: a prompt's dry run names the option only
/// when the refused command gave another.
pub const DEFAULT_PRECHECK_TIMEOUT: u64 = 1800;

/// `word` as one word of a POSIX shell command line.
fn shell_word(word: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "_-./:=+@%,".contains(c);
    if !word.is_empty() && word.chars().all(plain) {
        word.to_string()
    } else {
        format!("'{}'", word.replace('\'', "'\\''"))
    }
}

/// At the start of a `prove`: remove what an earlier refused run on this directory left for
/// its user to act on, the prompt and the name of the declaration a check stopped at. A later
/// reader then finds only what the last run wrote.
pub fn forget(private: &Path) -> Result<()> {
    for name in [PROMPT_FILE, REFUSED_DECLARATION] {
        let path = private.join(name);
        match std::fs::remove_file(&path) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(e).with_context(|| format!("cannot remove `{}`", path.display()))
            }
            _ => {}
        }
    }
    Ok(())
}

/// For the error a `prove` ends with: where its kind has a prompt, write the prompt, filled
/// in for the command `asked`, under `private/`, and note it in the error for [`lines`]. The
/// error comes back in every case.
pub fn with_prompt(mut e: anyhow::Error, asked: Option<&Asked>) -> anyhow::Error {
    let (Some(asked), Some(refusal)) = (asked, e.downcast_mut::<Refusal>()) else {
        return e;
    };
    let (Some(prompt), Some(named)) = (refusal.kind.prompt(), refusal.named.clone()) else {
        return e;
    };
    let mut said = format!("error: {}", refusal.text);
    if let Some(what) = refusal.what_to_do() {
        said += &format!("\nwhat to do: {what}");
    }
    let file = Layout::new(&asked.out).private(PROMPT_FILE);
    let text = prompt.filled(asked, &named, refusal.declaration.as_deref(), &said);
    // Best effort, like the file that names the declaration: the refusal stands without it.
    if std::fs::write(&file, text).is_ok() {
        refusal.prompt = Some((file, asked.out.clone()));
    }
    e
}

/// For the error of a run that had moved the proof of an earlier run out of `public/`
/// (`Layout::take_public`): note where that proof is, for the last of the [`lines`]. After such a
/// run `public/` is empty, and the proof it held is not lost. The error comes back in every
/// case, with the kind it has.
pub fn with_earlier(e: anyhow::Error, earlier: &[Earlier]) -> anyhow::Error {
    if earlier.is_empty() {
        return e;
    }
    let mut e = Kind::Other.of(e);
    if let Some(refusal) = e.downcast_mut::<Refusal>() {
        refusal.earlier = earlier.iter().map(Earlier::after_an_error).collect();
    }
    e
}

/// For the error of a run that ends before it takes `public/` over (`Layout::take_public`): if
/// `public/` holds a proof, the last of the [`lines`] says that it is an earlier run's. The
/// run changed nothing there, and the proof is not what the command asked for: after a refused
/// wrap, for one, it is still the proof the wrap was to hide. The error comes back in every
/// case, with the kind it has.
pub fn with_public_as_it_was(e: anyhow::Error, out: &Layout) -> anyhow::Error {
    let kinds: Vec<&str> = out.proofs_in_public().iter().map(|k| k.name()).collect();
    if kinds.is_empty() {
        return e;
    }
    let mut e = Kind::Other.of(e);
    if let Some(refusal) = e.downcast_mut::<Refusal>() {
        refusal.earlier = vec![format!(
            "`{}` was not changed: it holds the {} of {}, not of this command",
            out.public.display(),
            match kinds.len() {
                1 => format!("{} proof", kinds[0]),
                _ => format!("{} proofs", kinds.join(" and ")),
            },
            match kinds.len() {
                1 => "an earlier run",
                _ => "earlier runs",
            }
        )];
    }
    e
}

/// `pico-lean prompt <OUT>`: print the prompt the last refused `prove` on `out` wrote.
pub fn print_prompt(out: &Path) -> Result<()> {
    let file = Layout::new(out).private(PROMPT_FILE);
    let text = match std::fs::read_to_string(&file) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => bail!(
            "no prompt in `{}`: the last `pico-lean prove` on this directory was not refused \
             for something a prompt covers",
            file.display()
        ),
        Err(e) => return Err(e).with_context(|| format!("cannot read `{}`", file.display())),
    };
    print!("{text}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const GUIDE_TEXT: &str = include_str!("../../PROVING.md");

    /// The guide's section on refusals: from its heading to the next of the same level.
    fn section() -> &'static str {
        let start = GUIDE_TEXT
            .find("\n## 6. When `prove` stops\n")
            .expect("the guide has the section");
        let rest = &GUIDE_TEXT[start + 1..];
        let end = rest[3..].find("\n## ").map_or(rest.len(), |i| i + 3);
        &rest[..end]
    }

    /// The anchor GitHub gives a heading: lower case, punctuation dropped, spaces as hyphens.
    fn anchor(heading: &str) -> String {
        heading
            .to_lowercase()
            .chars()
            .filter(|c| c.is_alphanumeric() || *c == ' ' || *c == '-' || *c == '_')
            .map(|c| if c == ' ' { '-' } else { c })
            .collect()
    }

    #[test]
    fn the_guide_line() {
        let heading = section().lines().next().unwrap();
        let title = heading.strip_prefix("## ").unwrap();
        let (number, name) = title.split_once(". ").unwrap();
        assert!(
            GUIDE.starts_with(&format!("PROVING.md, section {number}, \"{name}\": ")),
            "{GUIDE}"
        );
        let link = GUIDE.rsplit_once(' ').unwrap().1;
        assert_eq!(
            link,
            format!(
                "https://github.com/brevis-network/pico-lean/blob/main/PROVING.md#{}",
                anchor(title)
            )
        );
    }

    #[test]
    fn every_kind_has_its_advice_and_its_place_in_the_guide() {
        let section = section();
        for &kind in Kind::ALL {
            match kind.in_the_guide_as() {
                Some(words) => {
                    assert!(kind.in_guide(), "{kind:?}");
                    assert!(
                        section.contains(words),
                        "{kind:?}: the guide lacks `{words}`"
                    );
                    // A kind of the table is on a row that says what to do.
                    if kind != Kind::Other {
                        let row = section
                            .lines()
                            .find(|line| line.contains(words))
                            .unwrap_or_else(|| panic!("{kind:?}: not on one line"));
                        let cells: Vec<&str> = row.trim_matches('|').split(" | ").collect();
                        assert!(
                            row.starts_with('|') && cells.len() >= 3,
                            "{kind:?}: not a row of the table: {row}"
                        );
                        assert!(!cells.last().unwrap().trim().is_empty(), "{kind:?}");
                    }
                }
                None => assert!(!kind.in_guide(), "{kind:?}"),
            }
            // What to do is one sentence on one line, and it is not the refusal's first word:
            // with a file that says what was refused, and without one.
            for what in [kind.what_to_do(true), kind.what_to_do(false)]
                .into_iter()
                .flatten()
            {
                assert!(!what.contains('\n') && !what.ends_with('.'), "{kind:?}");
                assert!(
                    what.starts_with(|c: char| c.is_lowercase() || c == '`'),
                    "{kind:?}"
                );
            }
            // A kind with a prompt has a row that names the prompt.
            if let Some(prompt) = kind.prompt() {
                let words = kind.in_the_guide_as().unwrap();
                let row = section.lines().find(|l| l.contains(words)).unwrap();
                let n = Prompt::ALL.iter().position(|p| *p == prompt).unwrap() + 1;
                assert!(row.contains(&format!("prompt {n}")), "{kind:?}: {row}");
            }
        }
        // A kind that leaves its user with the refusal's own words is one whose message has
        // them: the ones listed here, and no other.
        let own_words: Vec<Kind> = Kind::ALL
            .iter()
            .copied()
            .filter(|k| k.what_to_do(true).is_none() && k.in_guide() && *k != Kind::Other)
            .collect();
        assert_eq!(
            own_words,
            [
                Kind::Toolchain,
                Kind::UnfoldsPrivateTheorem,
                Kind::OneRunOnly,
                Kind::Timeout,
                Kind::LeafProofsKept,
                Kind::Locked,
                Kind::CardsRefused,
                Kind::ProofKept
            ]
        );
    }

    /// The text of the `n`th prompt in the guide: its fenced block.
    fn prompt_in_the_guide(n: usize) -> &'static str {
        let section = section();
        let start = section
            .find(&format!("\nPrompt {n}, "))
            .unwrap_or_else(|| panic!("the guide has no prompt {n}"));
        let block = &section[start..];
        let open = block.find("```text\n").expect("a fenced block") + "```text\n".len();
        let close = block[open..].find("\n```\n").expect("the block ends") + 1;
        &block[open..open + close]
    }

    #[test]
    fn the_guide_shows_the_prompts() {
        for (i, prompt) in Prompt::ALL.iter().enumerate() {
            assert_eq!(
                prompt_in_the_guide(i + 1),
                prompt.template(),
                "prompt {} of PROVING.md and pico-lean/prompts differ",
                i + 1
            );
        }
    }

    #[test]
    fn the_guide_explains_every_placeholder() {
        let section = section();
        let before = &section[..section.find("\nPrompt 1, ").unwrap()];
        for placeholder in PLACEHOLDERS {
            assert!(
                before.contains(&format!("`{placeholder}`")),
                "the guide does not say what {placeholder} stands for"
            );
            assert!(
                Prompt::ALL
                    .iter()
                    .any(|p| p.template().contains(placeholder)),
                "{placeholder} is in no prompt"
            );
        }
    }

    fn asked(options: &[&str], split: &[&str]) -> Asked {
        Asked {
            dir: PathBuf::from("/home/me/My Project"),
            proof: PathBuf::from("MyProof.lean"),
            theorem: "Foo.my_add_comm'".to_string(),
            challenge: PathBuf::from("Challenge.lean"),
            out: PathBuf::from("out"),
            options: options.iter().map(|s| s.to_string()).collect(),
            split: split.iter().map(|s| s.to_string()).collect(),
        }
    }

    #[test]
    fn a_filled_prompt_has_the_command_and_no_placeholder() {
        let named = Path::new("out/private/refused-declaration.log");
        let said = "error: refused\nwhat to do: change it";
        for prompt in Prompt::ALL {
            let command = asked(&["--public-module", "Lib.Basic"], &["--split", "auto"]);
            let text = prompt.filled(&command, named, Some("Priv.helper"), said);
            for placeholder in PLACEHOLDERS {
                assert!(!text.contains(placeholder), "{prompt:?}: {placeholder}");
            }
            // The declaration has a line of its own, which a prompt without a name lacks.
            let line = "\nThe declaration pico-lean stopped at: `Priv.helper`\n";
            assert!(text.contains(line), "{prompt:?}:\n{text}");
            let unnamed = prompt.filled(&command, named, None, said);
            assert_eq!(unnamed, text.replacen(&line[1..], "", 1), "{prompt:?}");
            assert!(!unnamed.contains("<Declaration>") && !unnamed.contains("\n\n"));
            // Every placeholder of the template is one that is filled.
            let mut rest = prompt.template();
            while let Some(at) = rest.find('<') {
                rest = &rest[at..];
                assert!(
                    PLACEHOLDERS.iter().any(|p| rest.starts_with(p)),
                    "{prompt:?}: an unknown placeholder at `{}`",
                    &rest[..rest.len().min(20)]
                );
                rest = &rest[1..];
            }
            assert!(text.contains("'/home/me/My Project'"), "{text}");
            assert!(text.contains(said), "{text}");
            assert!(text.contains(&named.display().to_string()), "{text}");
            let split = match prompt {
                Prompt::Unfold => "--split always",
                _ => "--split auto",
            };
            let command = format!(
                "`pico-lean prove MyProof.lean --theorem 'Foo.my_add_comm'\\''' --challenge \
                 Challenge.lean --out out --public-module Lib.Basic {split} --execute-only`"
            );
            assert!(text.contains(&command), "{prompt:?}:\n{text}");
            // Not one `--split` more than the command takes.
            assert_eq!(text.matches("--split ").count(), 1, "{prompt:?}");
        }
        // Without options the command has no gap where they would stand.
        let text = Prompt::TooLarge.filled(&asked(&[], &[]), named, None, said);
        assert!(
            text.contains("--challenge Challenge.lean --out out --execute-only`"),
            "{text}"
        );
        // A value is not read for placeholders.
        let mut odd = asked(&[], &[]);
        odd.theorem = "<OUT>".to_string();
        let text = Prompt::CheckerRule.filled(&odd, named, None, said);
        assert!(text.contains("--theorem '<OUT>' --challenge"), "{text}");
    }

    #[test]
    fn no_prompt_tells_its_reader_to_weaken_the_proof() {
        for prompt in Prompt::ALL {
            // Whatever the line breaks.
            let text = prompt
                .template()
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            assert!(
                text.contains("Do not change <Challenge> or the statement of the target theorem"),
                "{prompt:?}"
            );
            assert!(
                text.contains("`matches the challenge's: true`"),
                "{prompt:?}"
            );
            for (word, allowed) in [
                ("sorry", "no `sorry`"),
                ("native_decide", "no `native_decide`"),
            ] {
                let allowed_upper = allowed.replacen("no", "No", 1);
                for (at, _) in text.match_indices(word) {
                    let before = &text[..at + word.len() + 1];
                    assert!(
                        before.ends_with(allowed) || before.ends_with(&allowed_upper),
                        "{prompt:?} names {word} other than to rule it out"
                    );
                }
            }
        }
    }

    #[test]
    fn shell_words() {
        assert_eq!(shell_word("Foo.my_add_comm"), "Foo.my_add_comm");
        assert_eq!(shell_word("out/a-b_c.d"), "out/a-b_c.d");
        assert_eq!(shell_word("my proof.lean"), "'my proof.lean'");
        assert_eq!(shell_word("Foo.bar'"), "'Foo.bar'\\'''");
        assert_eq!(shell_word("Foo.«a b»"), "'Foo.«a b»'");
        assert_eq!(shell_word(""), "''");
    }

    #[test]
    fn the_kind_of_a_rule_is_read_from_the_last_line_of_the_log() {
        let dir = tempfile::tempdir().unwrap();
        let log = dir.path().join("precheck.log");
        for (text, kind) in [
            ("error: policy: private axiom\n", Kind::Axiom),
            ("error: policy: axiom outside the whitelist\n", Kind::Axiom),
            ("error: policy: target not found\n", Kind::TargetNotInProof),
            (
                "error: policy: inductive block not in Lean's staged form: a let over the \
                 block in a block's types\n",
                Kind::InductiveShape,
            ),
            (
                "error: policy: private Quot declaration\n",
                Kind::CheckerRule,
            ),
            // An error that is no rule of the checker, and a log without one.
            ("error: parse: line 3\n", Kind::Other),
            (
                "error: policy: private axiom\nerror: decode: cut off\n",
                Kind::Other,
            ),
            ("", Kind::Other),
            // Only the checker's own last error counts, not a line before it.
            (
                "error: policy: private axiom\nerror: policy: target not found\n",
                Kind::TargetNotInProof,
            ),
        ] {
            std::fs::write(&log, text).unwrap();
            assert_eq!(kind_of_rule(&log), kind, "{text:?}");
        }
        assert_eq!(kind_of_rule(&dir.path().join("none.log")), Kind::Other);
    }

    #[test]
    fn the_lines_of_a_refusal() {
        let plain = anyhow::anyhow!("something else");
        assert_eq!(lines(&plain), [format!("guide: {GUIDE}")]);
        assert!(lines(&Kind::Usage.of(anyhow::anyhow!("--gpu"))).is_empty());
        let own = Kind::Timeout.of(anyhow::anyhow!("timed out"));
        assert_eq!(lines(&own), [format!("guide: {GUIDE}")]);
        // The first kind stays, and the text is the error's, context included.
        let e = Kind::Other.of(Kind::Sorry.of(anyhow::anyhow!("inner").context("outer")));
        assert_eq!(kind_of(&e), Kind::Sorry);
        assert_eq!(format!("{e:#}"), "outer: inner");
        assert_eq!(lines(&e).len(), 2);
        assert!(lines(&e)[0].starts_with("what to do: the proof, or a declaration it uses"));
        // A context put on later leaves the kind readable.
        let e = e.context("this proof takes several parts");
        assert_eq!(kind_of(&e), Kind::Sorry);
    }

    /// The advice on one declaration over the whole heap points at the declaration only where
    /// a file names it; without one it says that this run could not name it. The advice after a
    /// failed run of the guest sends its reader to a log only where one is named. No other
    /// kind's advice depends on the file.
    #[test]
    fn a_declaration_no_file_names_is_not_pointed_at() {
        let log = Path::new("out/private/refused-declaration.log");
        let named = Kind::OneDeclarationHeap.naming(anyhow::anyhow!("over the heap"), log);
        let what = &lines(&named)[0];
        assert!(
            what.starts_with("what to do: rewrite the proof of that declaration only"),
            "{what}"
        );
        let unnamed = Kind::OneDeclarationHeap.of(anyhow::anyhow!("over the heap"));
        let what = &lines(&unnamed)[0];
        assert!(
            what.starts_with("what to do: this run could not name the declaration: "),
            "{what}"
        );
        assert!(!what.contains("that declaration"), "{what}");
        assert!(Kind::GuestOrProver.what_to_do(true).is_some());
        assert_eq!(Kind::GuestOrProver.what_to_do(false), None);
        for &kind in Kind::ALL {
            if ![Kind::OneDeclarationHeap, Kind::GuestOrProver].contains(&kind) {
                assert_eq!(kind.what_to_do(true), kind.what_to_do(false), "{kind:?}");
            }
        }
    }

    #[test]
    fn a_card_out_of_memory_is_told_from_other_failures() {
        let of = |said: &str| of_the_prover(anyhow::anyhow!("{said}"));
        // Pico's words for it, and a child's error that has them.
        for said in [
            "a card ran out of memory: riscv-0: device allocation failed",
            "GPU worker on device `1` failed: error: leaf 2 of 4: a card ran out of memory: …",
        ] {
            assert_eq!(kind_of(&of(said)), Kind::CardMemory, "{said}");
            assert_eq!(of(said).to_string(), said);
        }
        // The failed allocation in the words of CUDA and of the card library.
        for said in [
            "device allocation failed: Cuda(CudaError { code: 2, name: \
             \"cudaErrorMemoryAllocation\", message: \"out of memory\" })",
            "called `Result::unwrap()` on an `Err` value: ErrorMemoryAllocation",
            "Addw: the history entry failed: gpu_api::Error #-2",
            "cudaMallocAsync(&p, n, s)@trace.cu:9 failed: \"out of memory\"",
        ] {
            let e = Kind::GuestOrProver.of(of(said).context("leaf 1 of 2"));
            assert_eq!(kind_of(&e), Kind::CardMemory, "{said}");
            let text = format!("leaf 1 of 2: a card ran out of memory: {said}");
            assert_eq!(format!("{e:#}"), text);
            assert!(lines(&e)[0].contains("leave out of `CUDA_VISIBLE_DEVICES` the cards"));
        }
        // An allocation that failed while Pico set the cards up, in the words of its SDK.
        let said = "GPU proving failed: GPU proving failed: failed to initialize small-NTT twiddles for current CUDA \
                    device: CudaError { code: 2, name: \"cudaErrorMemoryAllocation\", message: \
                    \"out of memory\" }";
        assert_eq!(kind_of(&of(said)), Kind::CardMemory);
        // One while it proved, after which the run could not be cleared away.
        let said =
            "GPU proving failed: GPU proving failed: primary-mle-prover-0: device allocation \
                    failed: cudaErrorMemoryAllocation (the process is poisoned: 3 history slot(s) \
                    are still held after the drain)";
        assert_eq!(kind_of(&of(said)), Kind::CardMemory);
        // Every other way Pico's GPU pipeline ends or does not start, as its SDK words it at the
        // pinned revision, and the guest's commits.
        let (failed, refused) = (Kind::CardsFailed, Kind::CardsRefused);
        for (said, kind) in [
            // A stage of the pipeline panicked: the pipeline's own message begins as the SDK's
            // does.
            (
                "GPU proving failed: GPU proving failed: chunk 6: the constraints do not hold",
                failed,
            ),
            (
                "GPU proving failed: the pipeline produced no root proof",
                failed,
            ),
            // After the cards have proved.
            (
                "GPU proving failed: whitelist root exported without its vk",
                failed,
            ),
            (
                "GPU proving failed: cannot decode the root proof: unexpected end",
                failed,
            ),
            (
                "GPU proving failed: cannot decode the root vk: unexpected end",
                failed,
            ),
            (
                "GPU proving failed: cannot bind card 0: CudaError { code: 999 }",
                failed,
            ),
            // A card that another process holds for itself.
            (
                "GPU proving failed: no usable CUDA device: CudaError { code: 46, name: \
                 \"cudaErrorDevicesUnavailable\", message: \"busy or unavailable\" }",
                failed,
            ),
            (
                "a previous GPU prove failed in this process; restart the process to prove again",
                failed,
            ),
            // The pipeline does not start: the text is the reason, and no card is held.
            (
                "GPU proving failed: no usable CUDA device: device count is 0",
                refused,
            ),
            (
                "GPU proving failed: card 0 has 16.0 GiB; GPU proving needs at least 22 GiB",
                refused,
            ),
            (
                "GPU proving failed: the whitelist does not carry the trusted root",
                refused,
            ),
            (
                "GPU proving failed: the prover hardware config is already latched to Tier24GB, \
                 not Tier32GB: an earlier emulation in this process read it first (set \
                 PICO_GPU_MEM to pin it)",
                refused,
            ),
            (
                "GPU proving failed: the AOT snapshot thread cuts a chunk into 4 segments, each \
                 holding a history slot until the chunk is whole, and the process holds at most 2 \
                 (EVENT_POOL_SIZE); raise the event pool size",
                refused,
            ),
            (
                "GPU proving failed: 32 history slots would pin 21 GiB of this host's 24 GiB; \
                 lower the pool size",
                refused,
            ),
            // The host's memory, though CUDA names a failed allocation.
            (
                "GPU proving failed: pinning 32 history slots: cannot pin 700000000 bytes for a \
                 history slot: \"cudaErrorMemoryAllocation\"",
                refused,
            ),
            (
                "GPU proving failed: a run with sub-proofs proves on one machine, and \
                 MLE_TWO_MACHINE asks for two",
                refused,
            ),
            (
                "the guest's commits cannot be proved: chunk 2 commits a digest in part",
                Kind::GuestCommits,
            ),
        ] {
            assert_eq!(kind_of(&of(said)), kind, "{said}");
            assert_eq!(of(said).to_string(), said);
        }
        // The host's memory, and a failure of another kind.
        for said in [
            "pinned host allocation failed: ErrorMemoryAllocation",
            "GPU proving failed: GPU proving failed: mle-riscv-preparer-0: pinned host allocation \
             failed: ErrorMemoryAllocation",
            "chunk 6: the constraints do not hold",
            "Addw: the history entry failed: gpu_api::Error #-201",
        ] {
            assert_eq!(kind_of(&of(said)), Kind::Other, "{said}");
            assert_eq!(of(said).to_string(), said);
        }
    }

    /// The error of a child is its parent's: the same text and the same lines after it.
    #[test]
    fn an_error_handed_over_is_taken_over_whole() {
        let log = Path::new("out/private/split/agg-prove.log");
        let failed = || anyhow::anyhow!("proving failed").context("the aggregator's proof");
        for e in [
            Kind::GuestOrProver.naming(failed(), log),
            Kind::CardMemory
                .of(failed())
                .context("the leaf proofs are kept"),
            failed(),
        ] {
            let back = error_of_the_child(&error_for_the_parent(&e)).unwrap();
            assert_eq!(kind_of(&back), kind_of(&e));
            assert_eq!(format!("{back:#}"), format!("{e:#}"));
            assert_eq!(lines(&back), lines(&e));
        }
        for none in ["", "{}", r#"{"kind": "NoSuchKind", "text": "t"}"#] {
            assert!(error_of_the_child(none.as_bytes()).is_none(), "{none}");
        }
    }

    #[test]
    fn a_prompt_is_written_for_the_kinds_that_have_one_and_printed() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out dir");
        let layout = Layout::new(&out);
        layout.create().unwrap();
        let mut command = asked(&[], &[]);
        command.out = out.clone();
        let named = layout.private(REFUSED_DECLARATION);
        std::fs::write(&named, "the declaration: Private.name\n").unwrap();
        // No prompt in a fresh directory.
        let none = print_prompt(&out).unwrap_err().to_string();
        assert!(none.starts_with("no prompt in `"), "{none}");
        // A kind without a prompt writes none; one without a named file neither.
        for e in [
            Kind::Sorry.naming(anyhow::anyhow!("refused"), &named),
            Kind::Axiom.of(anyhow::anyhow!("refused")),
        ] {
            let e = with_prompt(e, Some(&command));
            assert!(!layout.private(PROMPT_FILE).exists());
            assert!(lines(&e).iter().all(|l| !l.starts_with("prompt: ")));
        }
        let refused = anyhow::anyhow!("refused");
        let e = Kind::DeclarationRefused.of_declaration(refused, &named, "Private.name");
        let e = with_prompt(e, Some(&command));
        let text = std::fs::read_to_string(layout.private(PROMPT_FILE)).unwrap();
        // The prompt, a private file, names the log and the declaration.
        assert!(
            text.contains(&shell_word(&named.to_string_lossy())),
            "{text}"
        );
        assert!(text.contains("stopped at: `Private.name`\n"), "{text}");
        assert!(text.contains("error: refused\nwhat to do: the checker does not accept"));
        // What is printed names the two files and never the declaration.
        let printed = format!("error: {e:#}\n{}", lines(&e).join("\n"));
        assert!(!printed.contains("Private.name"), "{printed}");
        let debug = format!("{e:?} {:?}", e.downcast_ref::<Refusal>().unwrap());
        assert!(!debug.contains("Private.name"), "{debug}");
        let last = lines(&e).pop().unwrap();
        assert!(last.starts_with("prompt: "), "{last}");
        assert!(last.ends_with("'` prints it"), "{last}");
        print_prompt(&out).unwrap();
        // The next run starts without either file.
        forget(&layout.private).unwrap();
        assert!(!layout.private(PROMPT_FILE).exists() && !named.exists());
        forget(&layout.private).unwrap();
        assert!(print_prompt(&out).is_err());
    }
}
