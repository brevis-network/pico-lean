# pico-lean architecture

How `pico-lean` is put together: who runs what, what crosses from the prover to the verifier, what
each side has to trust, and where each piece lives in the code. [README.md](README.md) covers
installation and usage, [PROVING.md](PROVING.md) the prover's steps, [VERIFYING.md](VERIFYING.md)
the verifier's; this file assumes you have read the README's "How it works" section.

## The idea in one paragraph

A prover wants to convince a verifier that a Lean 4 theorem, whose statement they agreed on, has a
proof, without handing over the proof. The prover runs a Lean kernel checker
([nanoda_lib](https://github.com/ammkrn/nanoda_lib)) on the proof inside a Pico RISC-V guest
program. The guest succeeds only if the proof checks, and then commits a short `PublicStatement`
(theorem name, digest of its statement, root of the public environment, axiom whitelist). Pico
turns that run into a succinct proof. The verifier checks the proof, recomputes the
`PublicStatement` it expects from **its own** copy of the challenge, and accepts only if the
committed bytes are exactly those.

Two guest programs check a proof in one run. The default one is described first. The second
(`--checker both`) also runs [con-ron](https://github.com/leanprover/con-ron) and commits only if
both checkers accept; see [The second guest](#the-second-guest). Two more, the leaf and the
aggregator, make a proof in several parts; see "In several parts" under the prover pipeline and
[Changing the guest](#changing-the-guest).

## Overview

```mermaid
flowchart LR
  subgraph Prover["Prover machine (pico-lean prove)"]
    P1["lake build + leanexport<br/>MyProof closure"] --> P3
    P2["leanexport public env<br/>(Challenge imports + --public-module)<br/>→ Merkle tree, cached"] --> P3
    P2 --> PE["own Challenge export<br/>→ expected PublicStatement"]
    PE -. "must match" .-> P4
    PE -. "must match" .-> P6
    P3["prune_for_guest<br/>pruned export + witness"] --> P4["native precheck<br/>(same check_export_binary, child process)"]
    P4 --> P5["Pico guest<br/>check_export_binary → commit PublicStatement"]
    P5 --> P6["Pico prover<br/>COMPRESS (default), Groth16 or PLONK wrap"]
  end
  subgraph Verifier["Verifier machine (pico-lean verify)"]
    V1["verify proof<br/>COMPRESS: vkey pin + verify_compress<br/>Groth16, PLONK: gnark verify"] --> V3
    V2["own Challenge.lean export<br/>+ own public env root<br/>→ PublicStatement::expected"] --> V3["committed bytes ==<br/>expected.encode() ?"]
  end
  P6 -- "public/: proof + committed.bin" --> V1
  C(["agreed: Challenge.lean, theorem name,<br/>--public-module list,<br/>guest program id"]) -.-> Prover
  C -.-> Verifier
```

Only `out/public/` crosses the line. `out/private/` (exports, guest input, logs) stays with the
prover.

## Components

### Crates and directories

| Path | What it is |
|---|---|
| `pico-lean/` | The host CLI. Builds and exports Lean, prepares guest input, runs the precheck, drives the Pico prover, and verifies. Links Pico's prover (`sdk/prover`), verifier and VM by git revision (`pico-lean/Cargo.toml`). |
| `guest/statement/` | `pico-lean-statement`: the code **shared by the guest and the host**. Export parsing (through nanoda), canonical digests, the public-environment Merkle tree, the checking procedure `check_export_binary`, guest I/O types and the `PublicStatement` encoding. |
| `guest/src/main.rs` | The guest program: about 20 lines that read the input, decode the export (`parse_export_binary`), call `check_parsed_export_raw_witness`, and commit or panic. |
| `guest/leaf/`, `guest/agg/` | The two programs of a proof made in several parts, each as thin: the leaf checks one segment of the private declarations (`check_leaf`) and commits a leaf record; the aggregator walks the leaves' lists (`aggregate`), claims every leaf's record and commits the statement. |
| `guest/vendor/nanoda_lib/` | Vendored nanoda_lib at `7aa17cf`, with the changes listed in [`guest/vendor/PATCHES.md`](guest/vendor/PATCHES.md). |
| `guest/elf/` | The four prebuilt guests (`pico-lean-guest.elf`, `pico-lean-guest-both.elf`, `pico-lean-leaf.elf`, `pico-lean-agg.elf`); `pico-lean/build.rs` embeds them into the CLI. `guest/build-elfs.sh` builds them. |
| `guest/both/` | The second guest program, a member of the guest workspace: the same 20 lines, calling `check_export_binary_both`. |
| `guest/conron/` | `pico-lean-conron`: con-ron driven the tool's way (`driver.rs`), a reader of the binary export for it (`frontend.rs`), and the check of the second guest. Shared by that guest and the host. |
| `con-ron-core` (not in the tree) | A git dependency of `guest/conron`, pinned to commit `204009c` of [con-ron](https://github.com/leanprover/con-ron) and used unmodified. |
| `guest/elf-tests/` | Tests of the prebuilt ELFs: their ids, how they halt, and runs in Pico's emulator against the native checks. |
| `examples/` | Lake projects, each with a `Challenge.lean` and a `MyProof.lean`. Those listed in `proofs.tsv` also ship a proof in `proof/public/`, made by `regen-proofs.sh`. |
| `env-roots/` | The recorded public-environment roots of the examples (`roots.json`), and the script that recomputes them (`check.py`). See [The public-environment root](#the-public-environment-root). |
| `tests/` | The test matrix ([`tests/MATRIX.md`](tests/MATRIX.md), `run_matrix.sh`), the Groth16 and PLONK tests, Lean fixtures and export generators. |
| `bench/` | Phase-by-phase measurement of one sample ([`bench/README.md`](bench/README.md)). |

This repository is one Cargo workspace (`pico-lean`, `guest/statement`, `guest/conron` and
`guest/elf-tests`); the guests are a workspace of their own, `guest/` (with `guest/both`,
`guest/leaf` and `guest/agg` as members), built with `cargo pico build` by `guest/build-elfs.sh`.

### CLI subcommands (`pico-lean/src/main.rs`)

| Command | Who runs it | What it does |
|---|---|---|
| `prove` | prover | The whole host pipeline below. `--execute-only` proves nothing: it stops after one run of the guest or, for a proof in several parts, after the checks and every leaf's run in the emulator. |
| `prove-leaf` | prover | Proves the leaves of a stored split that have no proof yet; with `--execute-only` it runs them in the emulator and counts their global rows (`splitprove::prove_leaves`, `count_leaves`). |
| `aggregate` | prover | Proves the aggregator over the stored leaf proofs and writes `public/` (`splitprove::aggregate`); with `--groth16` or `--plonk`, wrapped as `prove` wraps. |
| `prompt` | prover | Prints `private/agent-prompt.txt`, the prompt for a coding agent that a refused `prove` wrote (`advice::print_prompt`). |
| `verify` | verifier | Checks a `public/` directory against the verifier's own Challenge (below). |
| `statement` | either | Prints the `PublicStatement` a correct proof commits (`public::expectation`). |
| `env-root` | either | Prints the public-environment root (`public::public_env`). |
| `vkey` | either | Prints the guest program id of an ELF (`vkey::vkey_of_elf`): the single-run guest's, or with `--program leaf` or `agg` that of the leaf or the aggregator. |
| `decode` | either | Decodes `committed.bin` to JSON. |
| `plonk-srs` | either | Makes the SRS directory a PLONK `--setup` reads, with the gnark backend (`plonk::build_srs`). |
| `__precheck` | internal | Hidden. The child process the precheck runs in (`precheck::check_in_process`). |
| `__unsealed` | internal | Hidden. The child that checks a refused proof once more with every checked theorem left a theorem, to say whether the advice on a private theorem's body applies (`precheck::unsealed_in_process`). |
| `__profile` | internal | Hidden. The child of the profile run (`profile::profile_in_process`). |
| `__leaf-precheck` | internal | Hidden. The child that checks one leaf under the heap model (`leaf::check_in_process`). |
| `__leaf-emulate` | internal | Hidden. The child that runs one leaf's guest in the emulator and counts its global rows (`leaf::emulate_in_process`). |
| `__card-tier` | internal | Hidden. The child that learns the memory tier of the cards for a process that keeps off them itself (`splitprove::card_tier_child`). |
| `__aggregate` | internal | Hidden. The child of `prove` that proves the aggregator on one card and keeps its proof for that `prove` (`prove::aggregate_child_cmd`). |
| `__run-emulate` | internal | Hidden. The child that runs the single-run guest in the emulator for its exact count of global rows (`onerun::emulate_in_process`). |

`prove`, `verify`, `statement` and `vkey` take `--checker nanoda|both` (`checker::Checker`, default
`nanoda`). It selects the embedded ELF, the check the precheck runs, and the `checker_id` of the
expected statement.

### Prover pipeline (`prove::run`)

1. **Refuse leaky settings.** `safety::refuse_debug_env` stops if any Pico variable that dumps
   witness data is set (`safety::REFUSED_ENV_VARS`, or any name containing `DUMP`).
2. **Export the proof.** `lean::Toolchain::build` gives Lake the proof file's path
   (`lake build ./MyProof.lean`), then asks it, in one `lake query --json`, which `.olean` it
   made of that file (`./MyProof.lean:olean`) and which compiled files it has the file import,
   directly or not (`./MyProof.lean:setup`, the setup Lake hands the `lean` that compiles the
   file). The `.olean` has to be in the place of the file's module name in the project's own
   library directory, so that no other target of that name is exported in its place. Both
   commands run with `LAKE_RESTORE_ARTIFACTS=true`: with Lake's artifact cache on, Lake then
   still puts the files into the build directory. The files Lake named (`lean::Named`) are
   linked into a fresh directory under `private/`, each at the path its module name gives
   (`lean::ModuleDir`), and `Toolchain::export` runs the toolchain's `leanexport` on the proof
   module with that directory as its whole `LEAN_PATH`, restricted to the theorem: the theorem
   plus its whole dependency closure, as NDJSON (`private/export.ndjson`). `leanexport` finds a
   module by its name; it is shown the modules Lake compiled the file against, the toolchain's
   own library, and nothing else ([What an export reads](#what-an-export-reads)). The
   directory is removed once the exports are made. Only Lean v4.36.0 is accepted
   (`lean::LEAN_TOOLCHAIN`), because its exporter writes format 3.1.0, the only one the guest
   parses.
3. **Export the Challenge** (`public::build_public`, which builds the Challenge's file in the
   same way and each `--public-module` as a module, and asks Lake for the files of each; then
   `public::export_challenge_after_build`, from a second directory of links). Each build is
   followed by two looks at the workspace, beside the query: no library directory holds a
   name of the toolchain's library, and every git dependency is its repository at the pinned
   commit ([What an export reads](#what-an-export-reads)).
4. **Load the public environment** (`public::public_env`). The modules the Challenge imports, plus
   every `--public-module`, are exported in full, turned into a Merkle tree
   (`pubenv::build_public_env_with`) and cached as `env-<key>.bin` under `$PICO_LEAN_CACHE`,
   `$XDG_CACHE_HOME/pico-lean` or `~/.cache/pico-lean`. The key (`public::cache_key`) covers the
   `pico-lean` binary's own hash, the toolchain, the module list and the content of every
   compiled file the export reads (`public::files_digest`). From the Challenge export and this
   environment, compute the expected statement (`public::expected_statement`), exactly as the
   verifier will.
5. **Split the closure** (`pubenv::prune_for_guest`). Each *unit* (one declaration, or a whole
   inductive block) of the proof's closure is public if all its names are leaves with the same
   unit digest, private if none are. A partly public unit, or a public name whose unit digest
   differs from the published one or whose leaf is not axiom-clean, is refused. Private units are kept whole.
   Of public units only what stating them needs is kept, and public theorems lose their proofs.
   The result is the guest export plus a `PublicWitness`: a Merkle membership proof for every
   public name and a non-membership proof for every private one.
6. **Encode the guest input** (`guest_input_elements`): the pruned export in nanoda's binary form
   and the witness in a fixed layout (see [Guest input](#guest-input)), written to `private/`.
   **Native precheck** (`precheck::run`). Runs the guest's `check_export_binary` natively on those
   exact bytes in a child process (nanoda can panic or exit on bad input), with a model of the guest's allocator
   (`heapsim`) that stops the child with exit 75 if the guest would run out of heap. The model
   also notes where its bump pointer stood when the check of a declaration began: when the run
   passes the heap inside a check, that check goes on, and if it moves the pointer by a whole
   heap from its mark the child ends with exit 76 instead. That is one declaration which no
   run could hold, whatever the cut: a measurement and a lower bound, refused at once in every
   mode (`precheck::OneDeclarationOverHeap`), with the declaration named in a private file.
   The profile of a split, which has no limit on the run, makes the same test. A child still
   running at `--precheck-timeout` (default 30 minutes) is killed and `prove` fails. It must
   produce exactly the expected statement. Its output is a cycle and chunk estimate (from the bytes the
   check allocates and the size of the binary export). It is only a
   time saver: the prover controls it, so nothing relies on it. When the check refuses the proof,
   the declaration whose check was running goes to `private/refused-declaration.log`. After the
   profile of a split (below), whose check seals checked theorems as the leaves do, `prove` also
   asks whether the same check accepts the proof with checked theorems left as theorems
   (`passes_without_sealing`, host builds only) and, if so, prints the statement crate's advice.
   Every error of `prove`, `prove-leaf` and `aggregate` ends with what to do next (`advice`):
   the site that raises a refusal gives it its kind (`advice::Kind`), and `main.rs` prints the
   kind's lines after the error. Where the kind has a prompt for a coding agent, `prove`
   writes it to `private/agent-prompt.txt`, filled in for the command; the next `prove` on
   the directory removes it and `refused-declaration.log` first, before it looks at anything.
   The profile run, the precheck and the leaf checks call the statement crate's functions, so
   they seal a checked theorem exactly when the guests do: never in the single run, and in a
   leaf by a constant of that crate (`LEAF_SEALS_CHECKED_THEOREMS`), part of the split
   checker's identity; the host has no copy of it.
   **The rows of one run** (`prove::OneRunRows`). The precheck's figures give a band for the
   run's global rows (`rows::Model`; for the guest of `--checker both` the default guest's
   band times `SECOND_GUEST_ROWS_FACTOR`, a placeholder until that guest is measured). Even
   its high end within the limit less the margin a leaf is filled to
   (`cutter::ROW_MARGIN_PERCENT`): one run. Even its low end over the limit: several parts,
   where the proof can be made so. Otherwise, and always where it cannot (`--split never`,
   `--checker both`), the single-run guest is run in Pico's emulator in a child
   (`onerun::Emulator`, the hidden command `__run-emulate`, `rows::execute`), at the chunk
   size and for the GPU memory tier the run would be proved with, and its count decides: one
   run within the limit, several parts or a refusal over it. Nothing is refused on an
   estimate. The count stops once it has passed the limit. The salt is handed to the child on
   its standard input and written nowhere. The count is kept as `private/emulated.txt` with
   the digest of the four input vectors, that of the guest ELF, the chunk size and the tier,
   and before a proof in one run is made on it, it is read back and held to what is proved
   (`onerun::held`); for cards of the other tier the run is counted again. A dry run that
   counted takes its cycles, chunks and committed bytes from the counting run.
7. **Prove** with a fresh 32-byte salt from the OS RNG, in Pico whitelist mode
   (`Prover::builder(..).shipped_whitelist()`). Default: `prove_to(.., Phase::Compress)`, then a
   self-check with `pico_verifier::verify_compress`. With `--groth16` or `--plonk`: `prove_evm`,
   then gnark (`wrap::Plan::prove`) and a self-check of the proof file. Either way the committed
   bytes must equal the expected statement before anything is written to `public/`. Before a
   PLONK wrap the backend is asked whether its prover makes zero-knowledge proofs
   (`plonk::require_plonk`), when the run is prepared and again just before gnark is given the
   witness.
8. **Keep, check and hand over** (`kept::save`, `prove::release`, `Layout::publish`): one last
   step for a proof made in one run and for the aggregator's. The fresh proof is first put on
   disk, under `private/release/` (for a wrap: gnark's input), and released from there. The
   checks that are a verdict on the proof itself come first (`prove::verdict`: the committed
   statement, the aggregator's program id, `verify_compress`); a proof that fails one is not
   kept. Then the gnark step of a wrap and the public files. A failure there leaves the proof
   kept, and the error says where it is and what releases it.
   `public/` was empty when the run began (`Layout::require_empty_public`): `prove` takes it
   over from the earlier run (`Layout::take_public`) after these checks, which it makes before
   it builds anything of the project: the options, the project, the files given, among them
   the proof file and the Challenge as files of the project and a given `--elf` as a program
   Pico loads, a file in `public/` that this tool did not write, a `public` that leads into
   `private/`, the guest, the cache directory, the settings, and for a wrap the keys, the SRS,
   a gnark backend that is found, and under Docker directories without a colon in their paths
   (`Layout::require_own_public`, `wrap::Options::prepare`). The PLONK wrap runs its backend
   there; the Groth16 wrap does not, so a backend that does not run, an image that is not
   there or a Docker daemon that does not run fails its gnark step, after the proof is made
   and kept. A run refused at those checks leaves `public/` as it was, and the stored split
   of an earlier run, which `prove` removes only once it has taken `public/` over
   (`split::forget`). Where `public/` holds a proof the last line of such a run says that the
   proof is an earlier run's (`advice::with_public_as_it_was`). A proof
   that `public/` holds is then moved, with the files beside it, to a directory of its own
   under `private/earlier/`, named for its kind and the time (`compress-<time>`,
   `groth16-<time>`, `plonk-<time>`): copied into a new directory there and flushed to disk,
   which is given that name, and only then removed from `public/`. One line says so, before
   the removal, and the error of a run that fails afterwards ends with it again
   (`advice::with_earlier`). No proof under `private/earlier/` is replaced or removed. Only a
   whole proof is moved (`ProofKind::files`: the files `verify` reads for its kind, none
   empty), with those files and its `statement.json` if that is there; what else of this
   tool's `public/` holds, a dry run's files or what is left of a set, is removed. Nothing is
   put back after a failure: until a run writes its own files, `public/` stays empty, so no
   old proof looks like the failed run's. The run's files are
   written into a new directory under `private/` (`Layout::write_public`), which is moved into
   place as `public/` (`Layout::publish`); what stood there is moved under `private/` first,
   and named in a warning if it was not an empty directory. `public/` must then hold exactly
   the run's files, with the bytes the run wrote. Building the Challenge runs its code on the
   prover's machine in between, and that code can write files; whatever is in `public/` is
   what the prover sends. The check runs once: a program left running can still write after it.
   A later run of the same command finds a kept proof where it would start proving
   (`prove::release_kept`) and releases it instead, if it is a proof of exactly what is asked
   then: the kind of proof asked for, the expected statement, the program asked for, and for a
   COMPRESS proof `verify_compress`. Anything else that is kept is removed there, with a line.
   `aggregate` starts on `public/` as `prove` does, in a directory that holds a stored split
   (`prove::aggregate_stored`): it moves a proof an earlier run left there to a directory of
   its own under `private/earlier/`, removes a dry run's files and the staging of a killed wrap, and then
   requires `public/` to be empty. What refuses the command comes before that: its flags, such
   as `--gpu` in the wrong build, a file in `public/` that this tool did not write, a stored
   split that is not there or cannot be read (`split::load`), what `wrap::Options::prepare`
   checks of a wrap, and the leaf proofs: a leaf without its proof file, or with a file that
   is not the proof the aggregator will claim (`splitprove::leaf_proofs`). The leaf proofs are not
   asked for where an earlier run kept an aggregator's proof of what is asked now
   (`prove::Kept::look`), which is released without them.

**In several parts** (`split::run`). When one run of the guest does not fit (the precheck ends
over the guest's heap, or the run's global rows are over the limit of one proof, by the
estimate's low end or by the count), or with `--split always`, the proof goes through these
steps before anything is proved. None of
them is trusted. All are native, except that every leaf's guest is also run in Pico's emulator:

- *Profile* (`profile.rs`). The unsplit check once more in a child, without a heap limit and on
  a deep stack. Through the observer the statement crate gives host builds
  (`check_export_binary_observed`) it reads the allocator model's counters around the check of
  every private declaration: bytes requested and in how many requests, live bytes and their
  peak, the model's bump pointer, the stack depth. The observer is told an index only, so the
  run requests what the guest requests. The same run records, per check, which declarations
  the checker looked up in its environment: a recorder in the vendored nanoda
  (`guest/vendor/nanoda_lib/src/lookup.rs`) that exists in host builds only (the feature
  `lookups`, which the statement crate's `host` feature turns on and a build for the guest's
  target refuses), is told the index of a declaration the environment has just found, and is
  read by nothing in the checker.
- *Table* (`table.rs`). Per unit of the guest export: what the profile measured, the units it
  refers to (from `Analysis`), the units its checks looked up, and what it adds to an export.
  The export's names, levels and expressions are one graph, so a term shared by several
  declarations counts once per leaf. A record's size is kept without its references to other
  records: a reference is an index, written in as many bytes as it needs, and a leaf's tables
  are numbered afresh, so the same reference is shorter in a leaf than in the whole export.
- *Cut* (`cutter.rs`, pure). Walk the private units in checked order with a current leaf; a unit
  joins it while the high end of the leaf's estimated global rows stays within Pico's limit
  less a margin (`ROW_MARGIN_PERCENT`), its estimated heap within the heap budget, and its
  predicted cycles within `--split-cycles` when that is set. The estimate counts the leaf's
  own units whole and the interface of every public and assumed unit it is given. Cycles are
  predicted from the bytes of the leaf's export and from the bytes and requests its checks
  made of the allocator in the profile run (`CostModel`), and the rows from the cycles
  (`rows.rs`). The constants are fitted on runs of the guests, so a change of the checker can
  put them off (see [Changing the guest](#changing-the-guest)). A unit over a budget alone gets
  a leaf of its own, and so does one estimated over the guest's whole heap or over the row
  limit: no estimate refuses anything, and the cutter refuses only an export without a private
  declaration.
- *Leaves* (`leaf.rs`). For each leaf, `pubenv::prune_for_leaf_keeping` writes its export and
  `LeafWitness`: the leaf's own units whole, and of the other units only those its checks
  looked up in the profile run, the kernel-special units the unsplit export holds
  (`KERNEL_NAMES`) and, in the leaf that establishes the target, those the target's statement
  reaches. `check_leaf`, the code the leaf guest runs, is run on exactly
  the leaf's four input vectors in a child under the heap model. It returns the leaf's
  173-byte record and the two lists the record commits to. Then the leaf guest itself is run
  in Pico's emulator on the same four vectors, in a child (`leaf::Emulated`, `rows::execute`):
  it must commit that record, and the shapes of the run's chunks give the leaf's exact count
  of global rows, kept in the leaf's directory (`emulated.txt`) with what it holds for: the
  digest of the four vectors, that of the leaf ELF, the chunk size, and the GPU memory tier
  (Pico cuts the records of some precompiles by the memory of the cards, so a count is of one
  tier; the child is started with `PICO_GPU_MEM` set to the tier it is to count for). The
  emulator hands its records on one at a time, so a run holds a few of them whatever its
  length. A leaf that runs out of heap in its check, or whose count is over the row limit, is
  cut in two, and the halves are checked again; one declaration over either alone ends the
  run, with its name in `private/split/failure.log`. In a build without the guest ELFs no
  leaf is emulated: a leaf whose estimate is over the row limit is then cut while it can be,
  and none is refused. A leaf whose check is refused ends the run (`split::check`): a checked
  theorem is an axiom from then on in every leaf, so no other cut would pass. The single run
  does not seal, so a proof refused only for this reason passes in one run, which the advice
  says. Once a leaf has ended the run, no further leaf is started.

  What a leaf is given is the prover's choice of input, as the whole export is. It cannot make
  a false statement accepted: the guest binds every declaration it is given, and one that is
  absent is at most a constant the checker never opens. It can change which proofs are
  accepted, but only for inputs this tool does not write. The tool's leaves agree with a
  sealed single run because a check depends on two things, and both are the same in the leaf.
  One is the declarations it looks up: it finds in its leaf every declaration it found in
  that run, and none it did not. The other is which special names the export holds: nanoda
  fills a cache of about thirty names (`KERNEL_NAMES`), through which it reads literals and
  reduces arithmetic, from the export's table of names, without a lookup the recorder could
  see. So every leaf is given the kernel-special units of the unsplit export, by their
  interface, used or not. Not covered is a special name that the unsplit export holds only
  inside other names or terms, with no declaration: there the leaf's own check, below, is
  what decides. The tests follow every leaf of every cut of the fixtures and examples with
  the recorder and require the same lookups and the same outcome, declaration by declaration,
  and one fixture (`split/Str`) proves three facts about string literals whose checks look
  none of those names up. The leaf's own check on the reduced input is the gate before any
  proof. Should it refuse, the leaf is run once more with everything its units reach:
  accepted so, it is counted and reported (`Checked::refused_when_reduced`), and if that
  larger input is over the heap the leaf is cut in two like any other. None is expected. What
  could make a guest run differ from the native check of the same bytes is what could make it
  differ from the precheck of a single run: the stack and heap limits, and the build.
- *Aggregator* (`split::aggregate`). `aggregate`, the code the aggregator guest runs, walks the
  leaves' lists. Its claims are compared with the SHA-256 of the records the leaf runs returned,
  which stands natively for Pico checking each claim against a leaf proof, and its statement
  with the expected one.

`split::run` ends with the checked split (`Checked`: every leaf's record, lists and count, and
the aggregator's input, `Checked::request`). A leaf's four input vectors are not built again
when it is proved: they are read from its directory, because building them draws a new salt,
and the record would no longer be the one the aggregator claims. Files, all under
`private/split/`: `profile.txt`, `profile.txt.lookups` (what every check looked up) and
`profile.log`; `plan.json` (the cut, estimates, measurements and counts); `agg-request.bin`;
`statement.bin` (the statement the aggregator must commit, held to the Challenge's when the
split was checked); `failure.log`, if a split check failed, with the declaration it failed at;
and per leaf a directory `leaf-<first>-<end>/` with its four input vectors (`salt.bin`,
`request.bin`, `export.bin`, `witness.bin`), `record.bin`, `lists.bin`, `precheck.log`,
`progress` (the declaration its check has reached), `emulated.txt` (the count and what it
holds for) and `emulate.log`. Proving adds to a leaf's directory `root.v3` (its proof),
`prove.log` and, while the leaf is being proved, the lock `root.lock`; and to
`private/split/` the files `stages.tsv` and `agg-prove.log`, `agg-failure.json` while a `prove`
takes over the error of the process that proved the aggregator, and `agg-refused.log` if the
aggregator's function refuses its input; `table.log`, only when the cutter's table cannot be
built. Outside `private/split/`: `emulated.txt` and `emulate.log` of a counted single run, and
`unsealed.log`, the check without sealing that follows a refused profile run of a split.
`private/run.lock` is the lock of the output directory.

**The proofs of a split** (`splitprove.rs`). `split::load` reads a stored split back, so the two
steps also run as commands of their own (`prove-leaf`, `aggregate`).

One `pico-lean` at a time works on an output directory (`exclusive.rs`). `prove` and
`aggregate` hold `private/run.lock` alone; `prove-leaf` shares it with other `prove-leaf` runs
and holds the `root.lock` of the leaf it is proving alone, so a leaf another run is proving is
skipped. Up to four visible GPUs prove each leaf together in one process; with more than four
cards and two or more pending leaves, a `cuda` build partitions the cards into balanced groups
of up to four cards and starts one `prove-leaf` worker per group. Such a worker, and the process
that proves the aggregator for a `prove` on cards, are the ones that work on a directory another
holds alone: started by a `prove`, they take no lock on the directory and work under the one of
that `prove`, which waits for them, and they end when that `prove` does. A worker still holds the
lock of each leaf it proves.
The locks are the operating system's: they go with the process, and the files stay.
On a file system without locks a run warns and goes on. A leaf's proof is written whole or
not at all, under a temporary name first. Every `prove` removes the split an earlier run
stored, once it has found its project and its toolchain, has made the checks that come
before a build and has taken `public/` over, and before it builds anything
(`prove::forget_the_earlier_run`, which says what a new `prove` removes and when): the split
was checked for the project as it was then, and `prove-leaf` and `aggregate` are to find the
split of the last `prove` or none. A `prove` that cannot find its project, or that is
refused for its options or the keys of its wrap, removes no split.
So `prove`, once the earlier run's prompt is gone, asks `split::refuse_over_leaf_proofs`, in
every mode, before anything of a split is removed: no leaf proof is removed. `prove-leaf` and `aggregate` print
the theorem and the statement digest of the split they work on.

- *Leaves* (`prove_leaves`, `prove_leaf`). The leaf program, whitelist mode, on the four stored
  vectors, with Pico's SDK to its complete combine root; the committed bytes must be the record
  of the native check. The root is kept as `leaf-<first>-<end>/root.v3` (the SDK's v3 envelope).
  A leaf whose directory holds a root that verifies with its record is not proved again, and
  the last line of `prove-leaf` counts the leaves whose file verifies so, not the files. A
  leaf is proved only with a count taken on its input, by this leaf program, at this chunk
  size and for this prover's memory tier, and within the limit (`leaf::count_before_proving`).
  A planning run takes the tier from `PICO_GPU_MEM`, else 32 GB; a `cuda` build that proves
  takes it from its cards, and makes its prover first, because that is what reads them.
  A process that starts workers across two or more card groups (five or more visible cards with
  two or more pending leaves), or only counts for two or more cards, does not prove on the
  cards itself, and must leave them free: a prover keeps its memory pool on a card for as long
  as its process lives. It asks a child for the tier (the hidden command `__card-tier`, which
  makes the prover, prints the tier and ends), once, and each worker holds its leaves' counts
  to the tier of its own cards again.
- *Aggregator* (`aggregate`, `prove_aggregator`). The roots are read back from their files.
  Before anything is proved, the claims the aggregator's function returns natively are held
  against each root: the leaf program's id (from the embedded leaf ELF), the SHA-256 of the
  record, completeness, no claim of its own, the shipped whitelist root, and verification under
  the leaf program's identity (`check_leaf_roots`: it needs no prover, and names the leaf's
  file). Then the aggregator is proved through Pico's SDK. Each stored root is made a
  sub-proof (`Prover::verify_sub_proof_v3`): verified under the shipped whitelist and bound by
  hash to its leaf's record. `prove_to_with_sub_proofs` runs the guest and refuses, before
  anything is proved, claims that are not the sub-proofs given: fewer, more, in another order,
  of another program or of another record; this tool's message names the leaf
  (`splitprove::explain`). The SDK proves the run with one deferred node per sub-proof, to
  COMPRESS. With `--groth16` or `--plonk` it is `prove_evm_with_sub_proofs` instead, to the
  bundle gnark wraps: the wrap circuit is the one of a single run (it is the same for every
  program and pins the whitelist root), its two public inputs are the aggregator's program id
  and the digest of its committed bytes, and so the keys of one setup serve both kinds of
  proof. Every build proves the aggregator, a `cuda` build (`--gpu`) on one card, the first visible
  one: `aggregate` hides the others from itself before it uses CUDA (`splitprove::see_one_card`),
  and `prove`, which has counted its cards by then, starts a child that sees the one
  (`splitprove::aggregate_on_a_card`). The child keeps the proof under `private/release/`, where
  `prove` takes it as it takes any kept proof, or its error in `private/split/agg-failure.json`,
  which `prove` ends on. The committed bytes must be the native statement; the bundle must name the
  embedded aggregator; and the same last step as a single run's (`prove::release`) checks the proof
  as a verifier will before its files are written to `public/`.

`private/split/stages.tsv` records the seconds of every stage, and the peak resident memory of
every stage this process runs itself: a leaf's run in the emulator is a child process and has
`-` there.

Output that can quote private source never reaches the terminal: the private `lake build` log, the
export and pruning errors (`prove::private_error`), the precheck child's stderr, the guest's
stdout/stderr (`safety::Redirect`) and gnark's output all go to logs in `private/`.

`--execute-only` is a dry run: it writes `public/committed.bin` and `statement.json` whatever the
guest committed and only prints whether it matches the challenge. Its `public/` has no proof and is
not something to hand over.

### Guest (`guest/src/main.rs`, `checker::check_export_binary`)

The guest reads four inputs (`guest_input_elements`): salt, `GuestRequest`, the pruned export in
binary form, and the `PublicWitness`. It decodes the export with `parse_export_binary` and calls
`check_parsed_export_raw_witness`; `check_export_binary` is one call for both, which the host
and the second guest use. Together they:

1. decodes the export with nanoda's binary front end, which feeds every record through the same
   parser checks as the NDJSON path and refuses unsafe or partial declarations while decoding,
   and requires export format 3.1.0;
2. computes canonical digests of the parsed export (`canon::Analysis`);
3. checks the witness: each declaration has exactly one entry; a unit claimed public must verify
   by membership against `request.public_env_root` with its own unit digest and `axioms_ok`; a
   private name must verify by non-membership (the two adjacent leaves around it, or the
   first or last leaf at an end);
4. enforces the policy: no private axiom or `Quot`; every public axiom in the whitelist (by
   declaration digest, so a stronger axiom under the same name fails) and never `sorryAx`; the
   kernel's special names (`KERNEL_NAMES`) only from the public environment; private inductive
   blocks in the form Lean's kernel requires of a block as written (`check_block_staging`).
   This rule refuses the shapes of three open nanoda issues before nanoda sees them:
   - nanoda_lib#100: a type of the block may not refer to the block, and a constructor's type
     may refer to the block's types only;
   - nanoda_lib#95: a block type is used only at the block's own universe parameters;
   - nanoda_lib#101: a block type with a parameter that mentions the block, which nanoda takes for a
     type nested in itself. A constructor's type must be written out as the telescope of its
     parameters and fields, ending in its own inductive type: no binder and not the result may
     stand behind a definition or a `let` in head position, because nanoda reduces the type
     before it reads it. And every occurrence of a block type in a constructor's type must be
     applied to the block's parameters, so that neither reduction nor substitution into a
     container type can build the nested shape.

   For nanoda_lib#101 the vendored nanoda is also changed at the cause: it does not take a type of the
   block being declared for a container (`guest/vendor/PATCHES.md`). The rule asks of a
   private block what Lean's kernel asks of it, and more in two places, which [docs/security-and-limitations.md](docs/security-and-limitations.md) lists
   as limits: no `let` value or β-redex argument in the block's types may mention the block,
   and no type of the block may stand inside an index of a type of the block;
5. requires the target to be a private theorem and computes its statement digest;
6. turns public theorems into axioms of the same type (their proofs are never used), then
   type-checks every private declaration with nanoda, in export order. A checked private
   theorem stays a theorem, so a later proof may unfold its proof; a leaf of a proof made in
   several parts seals it instead (`LEAF_SEALS_CHECKED_THEOREMS`, part of the split checker's
   identity `checker_id_split`; [docs/large-proofs.md](docs/large-proofs.md) lists this among the limits of `--split`). The two
   checks so differ in both directions: a proof that needs the unfolding passes here and is
   refused by a leaf, and a check that fails only where the proof is unfolded is refused here
   and passes in a leaf (`guest/statement/tests/split_cuts.rs` holds a fixture of each).

Any failure panics, so the run exits non-zero and no proof exists. On success the guest commits
`PublicStatement::encode()`. The salt is read and never committed: it only makes the execution
trace, and so its public commitments, different for every proof.

### The second guest

`guest/both/src/main.rs` reads the same four inputs and calls
`pico_lean_conron::check_export_binary_both`, which runs two things in order and returns a
statement only if both succeed.

1. **con-ron on the private declarations** (`driver::check_private`).
   - `frontend::read_binary` decodes the binary export, record by record, into the record
     con-ron's own scanner produces for the same NDJSON line (`LineRec`), and hands each to
     con-ron's record builder (`export_c::apply_line`). This decoder is written separately from
     nanoda's: the two checkers read the same bytes with two readers.
   - The names con-ron's records declare must be exactly the names the witness lists, public and
     private, each once, and a record must be private as a whole or not at all.
   - con-ron's stages run as in its own driver: reserved names, built-in prelude, the export,
     preparation, index (`stream_index::build_index`), jobs (`checker::run_job`). The index is
     built from every record without checking any; a job checks one record against the records
     before it. Only the jobs of records that declare a private name, and of `Quot` records, are
     run, so the job of any other public record is skipped. A theorem enters the index with its
     type only, so public theorems need no proof here either.
   - The run fails unless every private name was declared by a record whose job ran.
2. **The default guest's check, unchanged** (`check_export_binary`, above): witness, policy,
   statement digest, nanoda.

What follows from this order:

- The second guest accepts only what the default guest accepts on the same input, because step 2
  is the default guest's whole check. con-ron can only add refusals.
- When both steps pass, con-ron and nanoda have checked the same private names. Step 1 takes the
  private set from the witness, which is the prover's claim at that point, and holds con-ron's
  reading of the export to the witness's names. Step 2 holds the witness to nanoda's reading:
  every declaration has exactly one entry, public only with a Merkle proof, private only with a
  non-membership proof.
- con-ron runs first, so an export it refuses never reaches the staging rule or nanoda: its
  refusals depend on neither.
- The statement carries its own `checker_id` (`checker_id_both`): SHA-256 of
  `"pico-lean/checker-both/v1\0"`, the default `checker_id`, the con-ron commit and
  `BINDING_VERSION`.

**The pin list.** con-ron carries a list of "pins" (`kernel::pins_text`, about 45,800 records):
for several Lean toolchains, the definitions and certificates it accepts for the built-in `Nat`
and `String` operations. Its driver decodes the list and passes it to every job. The second guest
passes an empty list, which is the list con-ron's decoder returns for a text with no record
(`"con-ron-pins/2\nend 0\n"`). Why this loses nothing here:

- A job reads the list in three loops and nowhere else: `check_str_cert_loop`, at the declaration
  that stores `String`; `check_div_mod_pin_loop`, at a definition named `Nat.div`, `Nat.mod`,
  `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft` or `Nat.shiftRight`; and
  `check_of_list_loop`, at `String.ofList` and `Char.ofNat`. Each loop accepts if some entry of
  the list passes and declines at the end of the list. Building the index does not read the list.
- So with the empty list the job at one of these eleven names (`driver::GATED_NAMES`) refuses,
  and the job of any other record does exactly what it does with the full list. The empty list
  can turn an acceptance into a refusal, at those names only, and never a refusal into an
  acceptance.
- The eleven names are all in `KERNEL_NAMES`, which step 2 requires to be public. In an accepted
  run their jobs are therefore never run, with either list. A test holds `GATED_NAMES` to
  con-ron's own lists of these names.
- The corpus test (`guest/conron/tests/corpus.rs`) compares the two lists record by record. On an
  export of all of `Init` (58,547 records) the 11 gated records decline with the empty list and
  the other 58,536 get the same verdict with both.

The full list is not used because decoding it costs about 325M guest cycles in every run, and
con-ron's decoder recurses once per record of the list, which does not fit the guest's 8 MiB stack.

**What con-ron takes from a public record.** The unit digests of the public environment bind what
nanoda reads. con-ron reads the same records its own way in two places.

- A `Quot` record states its kind (type, constructor, lift or induction), and con-ron installs
  its built-in quotient constant of that kind. nanoda does not read the kind and the digest does
  not cover it. So the second guest runs con-ron's own job for every `Quot` record, public ones
  included: the job holds the record to con-ron's quotient at the stated kind, and an export
  whose `Quot.mk` record claims another kind is refused.
- con-ron's preparation puts its own `Eq`, `Nat`, `Empty`, `False` and `Bool` first where the
  export has no copy of them.

Neither can make the second guest accept more than the default guest (step 2).

**What con-ron's own theorem covers.** con-ron comes with a consistency theorem proved in Lean
(`main_json_model` in its repository). The theorem is about con-ron's own driver in `--verified`
mode: it reads an NDJSON export with con-ron's parser, checks every record and uses the embedded
pin list. The second guest skips the jobs of public records other than `Quot` records, passes an
empty pin list and reads the binary export with `frontend.rs`, so the theorem does not cover it. What the second guest
uses is con-ron's per-record job, unmodified, as a second implementation that must agree with
nanoda.

**What it refuses that Lean accepts.** Everything the default guest refuses, and what con-ron
does not accept. con-ron never unfolds the proof of a theorem, so a private proof that checks
only by reducing another private theorem's proof (for example recursion on a private
`Acc`-like proof, closed by `decide` or `rfl`) is rejected; con-ron also declines constructs it
does not support. `tests/run_features.sh` dry-runs twenty proofs written to exercise different
kernel features (`tests/fixtures/lean/Features`): the default guest accepts all twenty and the
second guest 18. It refuses `unfold_private_theorem`, which is of that kind, and `have_rfl_big`,
on which con-ron overflows the guest's stack.

### Verifier (`verify::run`)

1. **Check the proof.**
   - COMPRESS: read `bundle.bin`, require its `vm_vk` digest to equal one of the `--vkey` values (exit 3; an undecodable bundle is exit 4), then
     `pico_verifier::verify_compress(bundle, proof.bin, committed.bin)` (exit 4).
   - Groth16 or PLONK (`wrap::Trust::verify`, to `groth16::verify` or `plonk::verify`): the
     verifying key must come from outside `public/`. The verifier builds gnark's public inputs
     itself, the program id in BN254 form (`vkey::vkey_hash_bn254(--vkey)`) and `committed.bin`,
     and runs `pico-gnark -cmd verify`. A proof gnark rejects, including one for another program
     id, is exit 4; a key the backend does not take (unreadable, the other system's, or a PLONK
     key made from the test SRS without `--plonk-test-keys`) is exit 1. Before that, a
     `--plonk-vk` file is held, by its SHA-256, to the key published in docs/wraps.md
     (`plonk::check_key`): another one is exit 1, unless `--plonk-test-keys` or
     `--plonk-unpublished-key` is given. Nothing in the proof file is trusted to say which
     program it is of, so the proof is checked under each `--vkey` given, sorted and each once
     (`verify::verify_wrapped`, `under_one_id`): the id is a public input, so the proof
     verifies under one of them at most, and that one is the program it is of, as the id the
     bundle names is for COMPRESS. A proof that verifies under none is exit 4, with every id
     tried named. One case is told apart: when a `--vkey` is the id of one of this build's
     programs (the two guests and the aggregator), a rejected proof that verifies under the id
     of another of them is exit 3, as in the COMPRESS path. The wrap is chosen from all the
     flags that bear on it (`wrap_trust` in `main.rs`): a mix of the two systems' flags is
     refused, never read as a request for the COMPRESS check.
   - Either way the proof is now valid for one of the programs `--vkey` names. If that program committed
     the checker id of this build's other checker, `--vkey` and `--checker` name different
     guests, and `verify` stops with exit 1 (`verify::refuse_contradictory_arguments`).
2. **Rebuild the expected statement** (`public::expectation`): build and export **its own**
   Challenge, load **its own** public environment, and call `PublicStatement::expected`. The
   target name is the verifier's `--theorem`, never read from the proof.
3. **Compare bytes** (`verify::judge`): `committed.bin` must equal `expected.encode()`. A
   difference is exit 5, with a field-by-field diff for the message only. A proof that
   differs in `checker_id` alone is of the expected theorem, statement and environment: its
   first line says that another version of the checker checked it, not that it proves another
   statement.
4. Print the theorem's type, pretty-printed from the verifier's own export (`pretty::target_type`),
   and `VERIFIED`.

Steps 1 and 2 run at the same time, and `verify` waits for both: the Challenge is built and
exported whatever the proof is worth. Their results are then taken in the order above, so a
proof that fails step 1 is reported with exit 3 or 4 even where step 2 failed too.

`statement.json` is never read. The exit codes (`verify::Failure::exit_code`) are listed in
[VERIFYING.md](VERIFYING.md#failures).

## Data formats

### Guest input

Four byte vectors, read in order with `read_vec` (`lib.rs`, `guest_input_elements`):

| # | Content | Encoding |
|---|---|---|
| 1 | salt | 32 random bytes |
| 2 | `GuestRequest { target, axiom_whitelist, public_env_root }` | bincode |
| 3 | the pruned Lean export, format 3.1.0 | nanoda's binary form (`NDBX` `01`): the NDJSON records in order, without keys, decimal numbers or explicit table indices (`parser/binary.rs`) |
| 4 | `PublicWitness { leaf_count, public: [(key, MembershipProof)], private: [(key, NonMembershipProof)] }` | `PLW\x01`, then little-endian integers, `u32` counts and lengths, raw 32-byte digests; trailing bytes refused (`encode_witness`) |

The host's encoder is untrusted: the decoder rebuilds the same records and runs every check the
NDJSON parser runs, so both forms of an export parse to the same `ExportFile`.

### `PublicStatement` (the committed bytes)

`PublicStatement::encode` writes the fields in this order, with no padding; `decode` refuses
trailing bytes. Integers are little-endian, strings are a `u32` length followed by UTF-8.

| Field | Bytes | Meaning |
|---|---|---|
| `format_version` | u32 | `FORMAT_VERSION`, 2 (version 1 ended in a 32-byte verifier challenge and is refused) |
| `checker_id` | 32 | for a proof made in one run, SHA-256 of `"pico-lean/checker/v1\0"`, then the nanoda commit and the patch name, each followed by a zero byte, then `GUEST_VERSION` (`checker_id()`); for the second guest, `checker_id_both()`. For a proof made in several parts, SHA-256 of `"pico-lean/checker/split/v1\0"`, then the nanoda commit, the patch name and `SPLIT_VERSION`, each followed by a zero byte, then one byte that says whether a leaf seals the theorems it has checked (`checker_id_split()`; see [Changing the guest](#changing-the-guest)) |
| `lean_export_format` | string | always `"3.1.0"`, a constant, not the prover's claim |
| `target` | string | the theorem's full name |
| `statement_digest` | 32 | digest of the theorem's type and of every unit that type reaches (`Analysis::statement`) |
| `public_env_root` | 32 | root of the public-environment Merkle tree |
| `axiom_whitelist_digest` | 32 | digest of the admitted axioms, each by name and declaration digest |

### Digests

All are SHA-256 with a domain tag (`canon.rs`, `merkle.rs`):

- **Declarations** hash bottom-up over expressions. Binder names and binder info are left out (the
  kernel ignores both); universe parameter names are kept. Names are encoded as structured
  component lists, never as dotted strings, so `foo.bar` and `«foo.bar»` differ.
- A **unit** is one declaration, or a whole inductive block (types, constructors, recursors),
  hashed together.
- The **statement digest** covers the target's name and type, and every unit its type reaches:
  definitions with their values, theorems by type only, inductive blocks whole. So a Challenge-local
  `def` is part of the statement.
- The **public-environment tree** has one leaf per declaration name, sorted by name key:
  `leaf = H(0 ‖ len ‖ key ‖ unit digest ‖ axioms_ok)`, `inner = H(1 ‖ left ‖ right)`, padded with
  zeros to a power of two, and `root = H("pico-lean/env-root/v1\0" ‖ leaf count ‖ top)`. Because the
  root binds the leaf count, two leaves can be shown adjacent, which is how a name is proved
  absent. `axioms_ok` says the unit's whole dependency closure, proofs included, uses only
  whitelisted axioms; units that fail stay in the tree (so their names cannot be reused
  privately) but cannot be loaded.

### Output files (`layout.rs`)

| File | Mode | Content |
|---|---|---|
| `public/committed.bin` | all | the committed `PublicStatement` bytes |
| `public/proof.bin` | COMPRESS | the COMPRESS proof (`export_compress_v5`) |
| `public/bundle.bin` | COMPRESS | the verifying-key bundle; its `vm_vk` is the program id |
| `public/proof.data` | Groth16 | the gnark proof |
| `public/proof.plonk` | PLONK | the gnark proof (610 bytes) |
| `public/statement.json` | all | informational JSON; never read by `verify` |
| `private/*` | all | exports, guest input, `lake`/precheck/prove/gnark logs (owner-only, mode 0700; `prove-leaf` and `aggregate` set the mode again, and `private/split/` and each leaf's directory are made with it) |
| `private/agent-prompt.txt` | all | after a refused `prove` whose kind has one: the prompt for a coding agent, filled in for the command; it names the declaration the check stopped at, where the tool knows it |
| `private/earlier/compress-<time>/`, `groth16-<time>/`, `plonk-<time>/` | all | a finished proof that `public/` held when a later run took it over: the public files of its kind and nothing private, in a directory named for its kind and the time it was moved (UTC, as `20261226T101530Z`; `-2`, `-3` follow where the name was taken). `pico-lean` neither replaces nor removes one: they are the user's to clear. `private/earlier/new-` and sixteen hex digits is such a proof being copied; the next run removes one that a killed run left |
| `private/release/` | all | a finished proof from the moment it is made until it is in `public/`: the COMPRESS proof, or gnark's input for a wrap, with the bundle and the committed bytes. Removed when the proof is released; what a failed release leaves is released or removed by the next run of the command |
| `private/wrap-*` | Groth16, PLONK | the wrap's staging directory, with a copy of the proof it hides in gnark's input files; removed when the wrap ends, and by the next run if that one was killed |
| `private/public-new-*`, `private/public-replaced-*` | all | the directory a run's public files are written into before it is moved into place as `public/`; and what stood in the place of `public/` at that moment, if it was not an empty directory. Both removed by the next run |

## What is public, what is private

| Public (in `public/` or agreed beforehand) | Private (never leaves the prover) |
|---|---|
| `Challenge.lean` and any project-local module it imports | `MyProof.lean` and the proof terms |
| theorem name, `--public-module` list, toolchain and dependency revisions | private helper lemmas and definitions |
| the guest program id | the exports in `private/`, the guest input |
| the proof (plus `bundle.bin` for COMPRESS), `committed.bin` | the salt (never written to disk; a leaf's salt is, under `private/split/`) |
| | logs, which can quote private source |
| | for a split: the cut, the exact number of private declarations (the proof shows roughly how many: "Scale" in [docs/security-and-limitations.md](docs/security-and-limitations.md)), every leaf's record and lists |

COMPRESS is not zero-knowledge: its public values reveal the chunk count and other size
information. The two wraps expose two public inputs, the guest id and a digest of
`committed.bin`, and a proof file of one size: the sizes COMPRESS reveals are private witness
there. Neither hides that a proof exists, or how long it took. See
[docs/security-and-limitations.md](docs/security-and-limitations.md) for what leaks.

### Why the PLONK proof reveals nothing of the witness

This is the basis of the zero-knowledge claim for `--plonk`. File and function names are those
of gnark v0.14.0 and gnark-crypto v0.19.0, the versions `pico-gnark` is built with.

*Claim.* For given public inputs, every witness gives the same distribution of `proof.plonk`,
up to a statistical error below 2^-220. The file then says nothing about the private Lean
proof beyond the public statement.

*Setting.* n = 2^25 is the domain size, ω a generator of the n-th roots of unity, τ the secret
of the SRS. A commitment to a polynomial p is [p(τ)]. The argument hands the reader p(τ) itself,
and τ: that only makes the reader stronger, and it is why nothing below rests on BN254 or on
how the SRS was made.

1. *What the proof holds* (`Proof` in gnark's `backend/plonk/bn254/prove.go`): commitments to
   the wires l, r, o, to the permutation polynomial z, to three parts h1, h2, h3 of the
   quotient, and to the range checker's committed values d; the values at a point ζ of l, r, o
   and of public circuit polynomials; z(ωζ); the value at ζ of the linearized polynomial; two
   opening proofs.
2. *What is redundant.* The verifier recomputes the linearized polynomial's value (`Verify` in
   `verify.go`), and with τ known each opening proof is a quotient of values already listed. So
   everything is a public function of twelve scalars: l, r, o at τ and at ζ; z at τ and at ωζ;
   d, h1, h2, h3 at τ.
3. *Where the randomness is* (all in `prove.go`). l, r and o each get a random polynomial of
   two coefficients times Xⁿ − 1, and z one of three (`initBlindingPolynomials`,
   `commitToPolyAndBlinding`). d gets two random entries in rows the circuit does not read
   (`bsb22Hint`). With the statistical zero-knowledge option, two more random values are moved
   between the parts of the quotient (`newInstance`, `h1`, `h2`, `h3`). (The two entries of d
   enter everything below only through d(τ), so they count as one random value.)
4. *The twelve scalars are uniform and independent, whatever the witness*, in the order the
   prover fixes them. d(τ) is shifted by a random multiple of a Lagrange value that is not
   zero. l(τ), r(τ), o(τ) are each shifted by a random value times τⁿ − 1. z(τ) and z(ωτ) are
   uniform by two of z's three coefficients, and the whole quotient h(τ) is a public function
   of the values so far plus a nonzero multiple of z(ωτ), so it is uniform too. h1(τ) and h2(τ)
   are shifted by the two extra random values, and h3(τ), which makes the three add up to
   h(τ), is then uniform as well. ζ is a hash of what came before; l, r, o and z each have one
   random coefficient left, so l(ζ), r(ζ), o(ζ) and z(ωζ) are uniform given everything else. A
   simulator that knows τ can therefore draw the twelve scalars at random and compute the rest.
5. *Why the option is needed.* Without it h1(τ) and h2(τ) have no randomness of their own:
   twelve scalars would rest on ten random values. `pico-gnark` passes the option on its one
   PLONK proving call, its tests fail if that call loses the option or a second call appears,
   and pico-lean refuses a backend that does not report it, asking again just before the
   backend is given the witness.

*Conditions.* The random values come from the operating system (`fr.Element.SetRandom` reads
`crypto/rand`). τⁿ ≠ 1, or the blinding would vanish; `pico-gnark` refuses such an SRS. The
circuit makes one commitment, and the 610-byte length of the proof is that of exactly one. The
proving key holds the points of that SRS: keys made by someone else are held to the hashes in
[docs/wraps.md](docs/wraps.md#optional-plonk-wrap). The error bound covers ζ, τ or a hash value falling on one of a few times n
exceptional points, with SHA-256 behaving as a random function.

*Not covered.* The time taken, the module list and that a proof exists; the files, memory and
swap of the prover's own machine; other users of that machine; and the `pico-gnark` binary
itself, which is trusted to be what its source says.


## Trust assumptions

What a verifier relies on when it accepts:

- **The guest program id** (`--vkey`). It names the exact guest ELF: nanoda at `7aa17cf` with the
  vendored patch, the `pico-lean-statement` crate, and `guest/src/main.rs`. Take it from a trusted
  source or from your own build of the guest, never from the prover. The second guest has its own
  id, which also covers `guest/both`, `guest/conron` and con-ron-core at `204009c`. For a proof
  made in several parts it is the aggregator's id. That id names the aggregator ELF and, through
  it, the leaf ELF: the aggregator claims leaf proofs under one leaf id only, which is compiled
  into it (`guest/agg/src/leaf_id.rs`).
- **Pico.** Its prover and verifier are sound, and the verifier's shipped recursion whitelist
  matches the prover's Pico revision (otherwise exit 4).
- **For Groth16, the verifying key.** Whoever runs setup can forge proofs; `--setup` keys are for
  tests only. The key must come from a setup you trust, independently of the proof.
- **For Groth16 and PLONK, the gnark backend it runs:** `PICO_GNARK_BIN` or `PICO_GNARK_IMAGE` if
  set, else a `pico-gnark` on `PATH`, else one built from the Pico source pico-lean was built
  against.
- **For PLONK, the SRS and the verifying key.** The key is computed from the wrap circuit and the
  SRS of the AZTEC Ignition ceremony, so a verifier can recompute it; a proof is as sound as that
  ceremony (one honest participant among 176) and gnark's PLONK. A key made from the unsafe test
  SRS is accepted only with `--plonk-test-keys`, and anyone can forge proofs for it. A key over
  the Ignition SRS can be another circuit's; `verify` takes the published one, by its hash, and
  any other only with one of two options: `--plonk-unpublished-key`, or `--plonk-test-keys`, which
  switches the comparison off for every key.
- **The verifier's own Lean side.** Its toolchain and `leanexport` produce the Challenge export and
  the public environment from which the expected statement is computed. Lake decides which
  compiled file stands for each module, and that a file it finds built is what its source
  compiles to ([What an export reads](#what-an-export-reads)).
- **The public environment.** Its declarations are loaded without kernel checking, and their
  `axioms_ok` flags come from the same build output. A dependency enters it through its sources
  at the pinned commit and through the code it runs when it is built. Compiled files that were
  not compiled from those sources on the verifier's machine (a downloaded `.olean` cache, a
  prebuilt archive Lake fetches for a package, a build directory that came with a copy) are
  trusted as they are, unless the package is compiled with `--from-source`.
  The verifier decides the `--public-module` list; any module added is trusted wholesale.
  [The public-environment root](#the-public-environment-root) says what the root depends on and
  what recomputing it establishes.
- **The `pico-lean verify` binary**, built from the same source as the pinned guest.

What a verifier does **not** rely on: anything the prover's host does (export, pruning, witness
construction, precheck); the prover's `statement.json`; the target name inside the proof (it must
match the verifier's `--theorem`). A malicious prover can hand-write any export or witness; only the
guest's checks and the verifier's byte comparison stand between it and a false accept, which is why
`tests/MATRIX.md` re-runs every host rejection with the host bypassed.

The guarantee is about nanoda, not the official Lean kernel. Soundness bugs in nanoda are bugs of
this tool. With the second guest a private declaration must also pass con-ron, so a wrong
acceptance needs both checkers to accept it; the policy, the witness check and the statement
digest are the same code in both guests.

## What an export reads

The statement digest and the root of the public environment are computed from the user's own
files, the sources of the dependencies at the commits the manifest pins, and the toolchain.
`leanexport` and `lean --deps` find a module by its name on a search path, and take the first
directory that has the module's root name. They are therefore never given a build directory
of the workspace. Four rules say what is read and what is refused; what is taken on trust
follows them:

1. **The exporter is shown the files Lake names** (`lean::Toolchain::build`,
   `lean::ModuleDir`). Lake hands the `lean` that compiles a module an explicit file for
   every module it imports; `lake query --json <target>:olean <target>:setup` gives the same
   list, for the file a command names and for each `--public-module`. For a module of the
   module system the setup lists what its elaboration reads, which lacks the private parts
   and what is imported privately, and an export reads those too: where a target is such a
   module, `lake setup-file` is asked what Lake gives a plain file that imports the targets,
   which is the whole closure with all its parts. The files are linked into a directory of
   the run's own (under `private/` for `prove`, in the cache directory and under a lock for
   the other commands; a later run removes one that a killed run left), and that directory
   is the whole `LEAN_PATH`. A directory of a package's library is linked whole where it
   holds, down to its last subdirectory, no compiled module besides the named ones and no
   link, so that a closure over Mathlib is a handful of links; where a compiled file that
   Lake did not name is left in a directory, that directory is made of links to the named
   files. A module that is imported and that Lake names no file for, which no package
   declares, ends the run (`UndeclaredModule`).
2. **The toolchain's modules come from the toolchain.** No package declares them, so `lean`
   finds them by search, in Lake's own build too, where the library directories of the
   workspace's packages come before the toolchain's. An entry under a root name of the
   toolchain's library (`Init`, `Std`, `Lean`, `Lake`, …) in one of those directories, as
   `lake env` lists them, is refused once the build is done, whether the build succeeded or
   not, and so is a module of the workspace under such a name (`ToolchainName`). With none
   there, what Lake compiled in this build was compiled against the toolchain's modules.
   A module that Lake compiled while such an entry was there and finds built now is not
   compiled again: Lake's record of a module does not cover the toolchain's modules it
   imports. The refusal therefore says to remove the entry together with what was compiled
   beside it, from the build directories and, where it is or was on for the workspace, from
   Lake's artifact cache, which `lake cache clean` empties as a whole; nothing can tell
   later that it was. The exporter's toolchain library is the
   pinned toolchain's whatever `LEAN_SYSROOT` says.
3. **Every package is the one the manifest pins** (`lean::check_dependencies`, after each
   build). Lake builds what the manifest pins, and warns where the lakefile no longer asks for
   what the manifest repeats of it: the URL and the revision (`inputRev`) of what it requires
   with `git`, and whether it is `git` or `path`. The warning is a refusal here
   (`lean::refuse_an_outdated_manifest`, `ManifestOutOfDate`), read from `lake env`, which
   loads the workspace and runs no code of a module. The commit that is built, `rev`, Lake
   compares with nothing: an entry whose `inputRev` is a full commit id has to pin that commit
   (`Pinned::refuse_another_commit`). VERIFYING.md says what is left to the reader of the
   manifest. Lake's file of overrides (`.lake/package-overrides.json`), which replaces entries
   of the manifest, is refused, and so is a library directory Lake compiles against
   that is in no package the manifest accounts for: not in the project, not in a `path`
   dependency, not in a checked checkout (`UnpinnedPackage`). A library is in a package's
   directory by the path Lake prints for it, so a build directory that is a link to another
   disk is in its place. Which packages Lake loads is asked of Lake: what the project
   and each entry of the manifest require (`lake query @:deps @<name>:deps …`, one question,
   the names as the manifest spells them). A name that is no package of the workspace fails
   the query, and a name Lake has a package for answers with the packages that one requires.
   Every package but the project is required by the project or by a package that is loaded,
   so the names of the answer are the packages Lake loads; the project itself, which a
   dependency can require back, is not counted among them. Lake looks a name up in the list
   of the packages it loaded; its own list of everything the project depends on
   (`@:transDeps`) is not used, because it leaves out what a package requires that was
   itself required by a package loaded after it, and fails where two packages require each
   other. Where the manifest has an entry that Lake does not load, the question fails and
   names one such entry: it is asked again for the entries whose directory one of Lake's
   library directories begins with, and then for every entry that an answer names and that
   was not asked for, so that a manifest with entries left over costs one more question,
   about half a second, whatever their number. A package with a `/` in its name cannot be asked for, because
   Lake reads the `/` as the end of the package's name: it is named by the package that
   requires it, and what it alone requires is not counted, which the count that follows
   refuses, naming that package. Every package Lake loads has to have its entry in the
   manifest, and Lake's list has to have one library directory for each of them and for the
   project. A git dependency of the manifest is held to its repository if the project or a
   loaded package requires it, or if a library directory of Lake's list begins with its
   checkout, as written or as resolved: the first does not go by where a package builds,
   which its lakefile chooses, and the second does not go by a name. One for which neither
   holds is passed over, whether or not a checkout of it is there. A `:` in what Lake joins into its list of library
   directories (the project's path, the directory of the packages, a package's name, the
   directory of a `path` dependency, a build or library directory a lakefile names) is
   refused: the list cannot be read then. A git dependency that Lake loads is its repository
   at the pinned commit: its checkout is
   at the manifest's commit, has no local change (`git status`, with untracked files listed
   whatever the user's settings; what git does not track under a package's `.lake`, and a
   `.DS_Store`, aside), has no file that git's index marks as one not to compare, and its
   repository tracks no file under `.lake`, no `.olean` file and no `.ltar` file. Lake takes
   a compiled file with a matching record of its build for up to date, and unpacks a
   module's archive in place of compiling, so files a repository tracks would stand for its
   sources, and Lake builds an edited checkout as it is (`CompiledInRepository`,
   `DependencyChanged`). The repository the project itself is in is held to the same for
   the files under the project. A file that git ignores is not seen. A `path` dependency is
   the user's own directory.
4. **`--from-source <package>`** (`lean::Toolchain::compile_from_source`) removes the package's
   build directory and has Lake read the lakefiles of the workspace from their sources
   (`lake -R clean`), and runs every Lake command of the run with `LAKE_NO_CACHE` (Lake
   fetches no prebuilt archive of a package by itself: neither the release a lakefile asks
   for with `preferReleaseBuild` nor a build from Lean's package index), with
   `LAKE_ARTIFACT_CACHE=false`, and with an empty directory of the run as `LAKE_CACHE_DIR`,
   because a package's own lakefile can turn the artifact cache on for itself. No setting
   keeps Lake from an archive that a lakefile asks for by name (`needs = [":release"]`), or
   from one that is kept beside the build directory: the run puts a `tar` first on Lake's
   `PATH` that records its call and fails. It is a link to `pico-lean` itself, which acts as
   that `tar` under the name, so it runs wherever the tool does, and it is run once when it
   is made. The run unpacks no archive, and where the build needs one it fails there and is
   refused (`PrebuiltArchive`). A package whose own build runs `tar` cannot be built in such
   a run, and the workspace is configured without the options an earlier `lake -K…` gave it.

Every Lake command of the tool runs with `LAKE_NO_CACHE=true` unless the user has set that
variable (`Toolchain::lake`). Left to itself Lake downloads a prebuilt build, without a word,
for a package that is not built yet and that asks for its release or that Lean's package
index serves one of; such files stand for the package's sources as tracked compiled files
would. A package that is not built yet is therefore compiled from its sources, and what is
built already is used as it is. A variable that is there without one of the words Lake
reads as yes or no is to Lake not set, and to the tool too. When a build fails, a line after
the error says, for the case that what failed is a package, that no prebuilt build was
fetched and how to get one outside the tool, for the proof's build as for the Challenge's;
it is left out where Lake's output names the file's own module, and nothing else, as what
failed, and it is not printed in a run with `--from-source` or where the user has set
`LAKE_NO_CACHE`. Lake's artifact cache is another thing, which `LAKE_NO_CACHE` does not touch:
Lake reads it for a package unless it is turned off for that package, by the package's own
lakefile first, then by `LAKE_ARTIFACT_CACHE`, then by the project's lakefile. The tool turns
it off only in a run with `--from-source`, where it also gives Lake an empty cache directory
because a package's own lakefile can turn the cache on for itself.

What is taken on trust: the code a dependency runs when it is built; what Lake finds built
and takes for up to date in a package that is not named with `--from-source` (a cache the
user fetched, what an earlier build compiled or fetched, an archive a lakefile asks for by
name, a module from Lake's artifact cache), since Lake compares a record of the
inputs and never the compiled file with its source; the project's own directory as the user
left it, with its build directory, Lake's compiled lakefiles under `.lake/config` and the
directories of its `path` dependencies (the copy Lake made of one, where the manifest says
`copy`), whose repositories are not looked at; a file outside a dependency's repository that
the repository tracks a link to; and the toolchain as installed, with which Lake compiles
whatever the environment says of another Lean.

## The public-environment root

The root is the one value through which a verifier trusts the libraries: the guest loads a public
declaration only by Merkle proof against it. `pico-lean verify` takes it from the verifier's own
project and from nowhere else: it computes it, or reads back what an earlier run on the same
machine computed ([the cache](#the-cache-and---refresh-env)). No option accepts a root.

### What determines it

The root is a function of the declarations `leanexport` writes for the root modules, and of the
leaf encoding ([Digests](#digests)). `leanexport` writes every constant in scope whose name is not
internal, plus everything those refer to, and skips unsafe ones. So the tree holds the libraries'
programs as well as their mathematics: of the 305,326 leaves of `ethlib-nonce-reuse`, 52,439 are in
the `Lean` namespace (mostly Lean's own elaborator and compiler) and 1,362 in `EthLib`.

| Input | Fixed by |
|---|---|
| The Lean toolchain: its prebuilt `Init`, `Std`, `Lean` and `Lake` libraries, the elaborator that builds every other module, and `leanexport` | `lean-toolchain`; only `leanprover/lean4:v4.36.0` is accepted |
| The root modules: those `Challenge.lean` imports directly (`Init` among them), plus every `--public-module`. Only their transitive closure counts | the Challenge's `import` lines and the agreed flag list |
| Every Lake package the closure reaches | its revision in `lake-manifest.json`: a git dependency has to be its repository's checkout at that commit, unchanged and without compiled files of the repository's, and nothing may replace an entry of the manifest ([What an export reads](#what-an-export-reads)). Nothing pins a `path` dependency |
| The project-local modules the Challenge imports | their source, their module names, and the project's lakefile, which sets the options they are compiled with |
| The leaf encoding | `canon.rs` and `merkle.rs` of the `pico-lean-statement` crate. The guest links them, so a change to the encoding comes with a new guest program id |
| The tree builder: which records enter, and the axiom whitelist behind `axioms_ok` | host-only code of the same crate (`pubenv.rs`, `strip_unsafe` in `canon.rs`, the axiom list in `lib.rs`). A change there can move the root without a new guest program id |

The root does not depend on the rest of `Challenge.lean` (the theorem and its local definitions
are in the statement digest instead), on `MyProof.lean` or on the guest program. Nor does it
depend on where the project and its packages sit on disk or on how many cores build them.
Mathlib's cache and a source build give the same root where the cache serves the files that the
sources build, which holds for part of Mathlib and not for all of it
([Determinism](#determinism)).

The root changes without any change to the mathematics when:

- a module from outside the closure is imported by the Challenge or added with `--public-module`,
  even one no proof uses, or such a module is dropped. Only the closure counts:
  `--public-module Std` gives the root of a Challenge that says `import Std`, and adding `Std` to
  `Lean` changes nothing, because `Lean` imports it.
- a package revision moves and any declaration in the closure differs: an added lemma, a tactic's
  implementation, a `def` turned into an `abbrev`, a renamed universe parameter, a private
  declaration moved to another file (its name contains the module's).
- a library is compiled from its sources where it was downloaded before, or the reverse, and the
  two builds do not hold the same declarations ([Determinism](#determinism)).
- the leaf encoding or the host's tree builder changes. Only the first comes with a new guest
  program id.

Binder names, comments and docstrings do not enter it. Attributes and notation enter only through
the declarations they generate. A public theorem's proof is not hashed, but the auxiliary
declarations it gives rise to are leaves, and its axioms decide `axioms_ok`. Unsafe and partial
declarations are left out.

### The cache and `--refresh-env`

`prove`, `verify`, `statement` and `env-root` export the public environment once and store the
root and its leaves as `env-<key>.bin` in the cache directory. The key covers the `pico-lean`
binary, the toolchain's version string, the list of root modules, and every compiled file the
export of the environment reads besides the toolchain's own: the module it is a part of, the
part, and the SHA-256 of its content (`public::files_digest`; Lake's own hashes of the files
are 64 bits wide and are not used). Those are the files of the modules the Challenge imports
and of the `--public-module`s; the Challenge's own module is not one of them unless a
`--public-module` is it or imports it (`lean::Named::files_besides_the_file`), so an edit of
the Challenge, and another Challenge with the same imports, find the stored environment.
Where the files are on disk does not enter. A later run with the same key returns the stored
root and exports nothing; a run after any of the files changed, by a rebuild, by
`lake exe cache get` or by `--from-source`, has another key and exports. The files are hashed
again after an export, which is refused if one changed meanwhile.

`--refresh-env`, on `env-root` and on `verify` alike, exports again whatever is stored and
replaces the entry. Pass it to compute a root in this run and not read it back, as when the
point is to compare roots, and when the cache file is reported as corrupt.

### What recomputing it establishes

Equal roots mean equal environments as far as the tree covers them: the same names, types,
definition values, inductive blocks and `axioms_ok` flags. They do not mean that anything checked
those declarations. That depends on where the `.olean` files came from:

| Where the `.olean` files come from | What the root then describes | What that leaves you trusting |
|---|---|---|
| the toolchain archive (`Init`, `Std`, `Lean`, `Lake`) | what the Lean release ships | the Lean release |
| `lake build` from source | what your own toolchain elaborated from the pinned sources, normally sending each declaration to the Lean kernel | the toolchain, and that nothing in the pinned sources (a metaprogram, `debug.skipKernelTC`) adds a declaration around the kernel |
| `lake exe cache get` (Mathlib and its dependencies) | what Mathlib's cache served. Lake accepts a cached module by the hash of its inputs (source, imports, toolchain); nothing compares the `.olean` with the source | the same, and the cache server and everyone who can upload to it |
| any of these, then `leanchecker` on the modules | the same files, each declaration in them well typed for the Lean kernel | the toolchain and its kernel, and, for cached files, that the cache's definitions and statements are those of the sources |

`pico-lean` builds what `lake build` builds: a dependency from source, unless prebuilt files for it
are already in place, Lake downloads a prebuilt archive for it, or Lake finds them in its
artifact cache. `--from-source <package>` builds one package from source whatever is in place
([What an export reads](#what-an-export-reads)). To build every dependency of your own project
from source, start without `.lake`, do not run `lake exe cache get`, and set `LAKE_NO_CACHE=1`
and `LAKE_ARTIFACT_CACHE=false`, plus `MATHLIB_NO_CACHE_ON_UPDATE=1` if you run `lake update`.
The root can then differ from the one the downloaded files give ([Determinism](#determinism)).

`pico-lean` never runs `leanchecker`. To run it yourself, in the Challenge's project:

```sh
lake env leanchecker --fresh NonceReuseCost.Challenge
```

`NonceReuseCost.Challenge` is the Challenge's module name. This replays every constant the Challenge's
module imports or declares, Lean core included, into
an empty kernel environment; unsafe and partial constants are skipped. Run it again for each
`--public-module`. On an environment of about 309,000 leaves (Lean core, Mathlib and EthLib;
somewhat larger than the Challenge's 305,326) it took about 5 minutes on one core and 3 GB of
memory.

### Recorded roots

[`env-roots/roots.json`](env-roots/roots.json) records, for each example and for Lean core
alone, the inputs above (toolchain and its commit, root modules, package revisions, hashes of the
project-local modules and of their lakefile), the leaf count, the root, and the command that
gives it. `python3 env-roots/check.py` recomputes every entry from a clean copy of the project,
with an empty cache, and fails on any difference, and without names also on an example that has
no entry. Name entries to check some of them: the two on all of Mathlib
(`elliptic-logarithm-search`, `ecdlp-sqrt12-search`, about 740,000 leaves each) take most of the
time ([Tests](#tests) has the figures). `--core` restricts it to the entries without packages,
`--libs source` starts without build directories and has Lake build the libraries from source:
with `LAKE_NO_CACHE`, so that Lake fetches no prebuilt archive of a package by itself, and with
its artifact cache off (a package whose lakefile asks for its release by name would still get
it: `--from-source` is what refuses that), and
`--inputs-only` compares the recorded inputs with the checkout without building anything.
For Mathlib and its dependencies the record is of the files `lake exe cache get` unpacks.
`--libs source` gave the recorded root for the other entries; for the two on all of Mathlib it
can report a difference that comes from the build and not from a changed library
([Determinism](#determinism)).

A recorded root is for comparison only. If `pico-lean env-root --refresh-env` prints the recorded
value for the same inputs, your build produced the recorded environment. That rules out any
difference in a name, type, definition value or `axioms_ok` flag, wherever it came from: another
revision, a cache that served something else, compiled files other than those the record was
made from. It does not cover what the tree leaves out. A match is never a reason to skip
computing the root from your own Challenge, and it holds for exactly those imports, flags and
revisions: a Challenge with one more `import` from outside the closure has another root.

When two roots differ, compare the inputs in the table above first, and how the libraries were
compiled. Then compare leaves: the cache file `env-<key>.bin` lists each one as name, key, unit
digest and `axioms_ok`.

The record does not depend on the guest program and holds no program id: a new guest leaves the
roots as they are unless it changes the leaf encoding. It names the domain tags of the digests
it was computed under, and `check.py` verifies that the checkout still has them. The record goes
stale
when an example's toolchain, manifest, project-local module or the Challenge's imports change, or
a digest tag does: `check.py --inputs-only` reports each of these without building anything. It
also goes stale when the host's digest or tree code changes under the same tags, which shows as
different roots when `check.py` recomputes them. `check.py --entry <name>` prints an entry as
recomputed.

### Determinism

The same `.olean` files give the same root, and `python3 env-roots/check.py` recomputes every
recorded one.

- A given `pico-lean` computes the root from the `.olean` files of the closure alone. It does not
  change with the path of the checkout, the number of cores, the build order or the time.
- On Linux x86_64, a source build of 1,801 modules of Mathlib and of what they import from its
  dependencies (6,270 files; all that `ethlib-nonce-reuse` reaches of these packages is among
  them) gives, byte for byte, what `lake exe cache get` unpacks, so both give the same root
  there. EthLib's files are the same on 1, 32 and 192 cores. Lean does not guarantee this for
  other modules or revisions, or for packages built from source on another platform: there, a
  different root can come from the build and not from a changed library.
- It does not hold for all of Mathlib. At v4.36.0 on Linux x86_64, a source build gives another
  `.olean.private` than the cache for nine modules, and other declarations in three of them:
  `Mathlib.Algebra.Homology.BifunctorHomotopy`, `Mathlib.Computability.PartrecCode` and
  `Mathlib.RingTheory.MvPolynomial.MonomialOrder`. In each, one proof comes with more of the
  private helper theorems that Lean generates for it (`<theorem>._simp_1_N`), five more in all,
  and in the second a definition generated for the proof has another value. No declaration
  written in the sources is added, is missing or has another type, and two source builds on one
  machine give the same files. An environment that holds one of the three modules, as that of a
  Challenge that imports all of Mathlib does, therefore has one root from the cache and another
  from a source build (`--from-source mathlib`).
- The toolchain's own 7,767 `.olean` files are byte-identical in its release archives for Linux
  x86_64, Linux aarch64 and macOS arm64: the Lean core part of every environment is the same on
  the three.
- The guest program is not an input: the roots did not change across changes of the guest,
  each with a new program id.
- `leanchecker --fresh` accepts the environment of EthLib's `Proofs.Secp256k1.Curve` as Mathlib's
  cache serves it.

## Module map

| File | Responsibility |
|---|---|
| `pico-lean/src/main.rs` | CLI parsing, subcommand dispatch, exit codes, printing |
| `pico-lean/src/prove.rs` | the `prove` pipeline, prover settings (concurrency, chunk size, threads, workers) and their memory model, cost estimate |
| `pico-lean/src/verify.rs` | the `verify` pipeline, `Failure` and its exit codes, byte comparison (`judge`) |
| `pico-lean/src/public.rs` | the public environment and its cache, Challenge export, `expected_statement` |
| `pico-lean/src/lean.rs` | lake project discovery, toolchain pin, `lake build`, `lake query`, the compiled files Lake names and the directory of links an export reads them from, the checks of the git dependencies, `--from-source`, `lean --deps`, `leanexport` |
| `pico-lean/src/advice.rs` | the kinds of refusal, the lines printed after an error of `prove`, `prove-leaf` or `aggregate`, the prompts for a coding agent (`pico-lean/prompts/`) and `prompt` |
| `pico-lean/src/precheck.rs` | the native precheck child and its estimate |
| `pico-lean/src/profile.rs` | the profile child: the unsplit check measured per private declaration |
| `pico-lean/src/table.rs` | the cutter's table from the guest export and a profile |
| `pico-lean/src/cutter.rs` | cutting the private units into leaves under budgets (pure), the plan as printed |
| `pico-lean/src/leaf.rs` | a leaf's input, the native run of its check and the run of its guest in the emulator (each a child), the count kept with a leaf and what admits the leaf for proving |
| `pico-lean/src/split.rs` | the split check: leaves, re-cuts, the aggregator's walk; `--split` on the command line; a stored split read back |
| `pico-lean/src/splitprove.rs` | the proofs of a split: a leaf to its root, the checks of stored leaf proofs against the aggregator's claims, the aggregator; `prove-leaf`, `aggregate` |
| `pico-lean/src/onerun.rs` | the count of a single run's global rows in the emulator (a child), the count kept with the run and what makes it the count of what is proved |
| `pico-lean/src/exclusive.rs` | one `pico-lean` at a time on an output directory: the lock of a run and of a leaf, and a leaf's proof written whole |
| `pico-lean/src/rows.rs` | Pico's limit on global rows, an estimate of a run's count, and the exact count from a run in the emulator |
| `pico-lean/src/heapsim.rs` | global allocator that models the guest heap in the precheck child |
| `pico-lean/src/groth16.rs` | gnark backend (binary or Docker), setup-key checks, Groth16 prove and verify; what the PLONK wrap shares is `pub(crate)` here |
| `pico-lean/src/plonk.rs` | the PLONK wrap: SRS directory, test keys, the backend's capability check, prove and verify |
| `pico-lean/src/wrap.rs` | the choice between the two wraps for `prove` and `verify` (`System`, `Options`, `Plan`, `Trust`) |
| `pico-lean/src/gnark_build.rs` | default `pico-gnark`: from `PATH`, or built once from the linked Pico source and cached |
| `pico-lean/src/vkey.rs` | program id from an ELF or a bundle, BN254 form, statement JSON |
| `pico-lean/src/layout.rs` | the `public/` and `private/` directories |
| `pico-lean/src/safety.rs` | refused debug variables, stdout/stderr redirect, open-file limit |
| `pico-lean/src/pretty.rs` | pretty-print the target's type from the verifier's export |
| `pico-lean/src/witness.rs` | test-only faults (`test-faults` feature): guest-input corruptions, other leaf proofs than the aggregator claims, host-side checks left out |
| `pico-lean/src/stmt.rs` | re-export of the statement crate, hex helper |
| `pico-lean/src/checker.rs` | `--checker`: which embedded ELF, which native check, which `checker_id` |
| `guest/statement/src/lib.rs` | constants (`checker_id`, axioms, kernel names), I/O types, `PublicStatement` |
| `guest/statement/src/canon.rs` | export parsing (binary in the guest, NDJSON on the host), canonical digests, units, statement digest, whitelist digest |
| `guest/statement/src/checker.rs` | `check_export_binary` (the guest's check), `check_leaf` (a leaf's), `check_block_staging`, `build_witness` |
| `guest/statement/src/split.rs` | a proof in several parts: the leaf record and witness, the list commitments that tie the leaves, `aggregate` (the aggregator's walk) |
| `guest/statement/src/merkle.rs` | the public-environment tree, membership and non-membership proofs |
| `guest/statement/src/pubenv.rs` | building the tree from a full export; `prune_for_guest`, `prune_for_leaf` (host only) |
| `guest/vendor/nanoda_lib/src/parser/binary.rs` | the binary export encoder (host) and decoder (guest) |
| `guest/src/main.rs`, `guest/leaf/src/main.rs`, `guest/agg/src/main.rs` | entry points of the single-run guest, the leaf and the aggregator |
| `guest/both/src/main.rs` | entry point of the second guest |
| `guest/agg/src/leaf_id.rs` | the leaf's program id, as the aggregator holds it |
| `guest/conron/src/lib.rs` | `check_export_binary_both`, `checker_id_both` |
| `guest/conron/src/driver.rs` | con-ron's stages, the jobs of private records, the pin-list argument (`GATED_NAMES`) |
| `guest/conron/src/frontend.rs` | the binary export decoded into con-ron's records |

## Changing the guest

There are four guest programs, each an ELF in `guest/elf/` with its own program id: the
single-run guest (`guest/src`), the second guest of `--checker both` (`guest/both`), and the
leaf (`guest/leaf`) and the aggregator (`guest/agg`) of a proof made in several parts. They are
the members of the `guest/` workspace, so one profile (with `overflow-checks`) and one patched
`sha2` build all four.

A program id is a function of the ELF, and an ELF contains its `main`, all of `guest/statement`
it links (shared with the host; host-only code sits behind the crate's default `host` feature,
which the guest build turns off), the vendored nanoda, the pinned `pico-sdk` and the patched
`sha2` fork named in `guest/Cargo.toml`. Any change there, even one that only moves lines (panic
locations are compiled in), can give new program ids that every verifier must re-pin: always
rebuild and re-check the ids.

A change to what a guest accepts should also change `checker_id`, and with it the committed
statement. `checker_id` is the hash of the nanoda commit, `NANODA_PATCH` and `GUEST_VERSION`:
bump `GUEST_VERSION`, or `NANODA_PATCH` for a nanoda change. The leaf and the aggregator commit
`checker_id_split` instead: the hash of the same nanoda commit and patch, of `SPLIT_VERSION`
and of the sealing setting (`LEAF_SEALS_CHECKED_THEOREMS`), so a change to the leaf's check
bumps `SPLIT_VERSION`. The aggregator commits the statement the single-run guest commits for
the same theorem, under that identity. The second guest has `checker_id_both`.

A change to the checker can also move the estimate `prove` chooses by: it is made from what the
native check asks of the allocator, which can change while the guest's cycles do not. The test
`the_estimate_follows_the_guest` (`cargo test --release -p pico-lean`) then fails, and the
constants it names are to be fitted again on runs of the new guests.

Rebuild with `guest/build-elfs.sh` ([docs/rebuilding-the-guests.md](docs/rebuilding-the-guests.md)).
It keeps the order the programs need: the leaf; its program id, written into
`guest/agg/src/leaf_id.rs`; the
aggregator, which claims leaf proofs under that id and no other; the single-run guest; the
second guest. So a change that moves the leaf's id moves the aggregator's as well. Commit the
ELFs together with `leaf_id.rs`, reinstall `pico-lean`, and update the ids in the README.
`guest/build-elfs.sh --check` fails if the committed files are not what the source builds to,
and a test of the CLI (`vkey.rs`) and one of `guest/elf-tests` fail if the constant is not the
id of the committed leaf ELF.

The script ends, in both modes, with the tests of the ELFs it built:

```sh
cargo test --release -p pico-lean-elf-tests
```

They read the single-run, leaf and aggregator ELFs as the prover decodes them and run them in
Pico's emulator, without a proof, against the native checks: every leaf of every cut of a fixture commits the record of
the native `check_leaf`; the aggregator commits the statement the single-run guest commits, under
`checker_id_split`, and the digest of its claims is the fold of the leaf ELF's own runs; inputs the native checks
refuse end with a non-zero exit code.

### What the aggregator's program id stands for

A verifier of a proof made in several parts pins one program id, the aggregator's, and compares
the committed statement. Neither it nor the proof system's verifier looks at the leaves. That
every leaf was checked rests on two properties of the aggregator program, which is why the id
has to be the id of this program and of no other:

- **The leaf's id is a constant of its source.** A claim names a program and the SHA-256 of
  what a run of it committed. If the id came from the input, a prover could name a program
  that commits anything.
- **It ends through the SDK's halt.** `verify_pico_proof` checks nothing when it runs. It
  folds the claim into a digest, and Pico checks the claims of a run only against the digest
  the run commits when it halts, which the SDK's halt does (`entrypoint!` and a normal return;
  a refusal is a panic, which halts with a non-zero exit code and proves nothing). A program
  that committed its statement and halted without committing that digest would get a valid
  proof, with a digest of zero and none of its claims checked, and nothing a verifier reads
  would show it.

`guest/agg/src/main.rs` has no `unsafe` code and no other way to end. Both properties are
properties of the ELF, which a new toolchain or SDK can change with no change of the source,
and no later step would show the loss. So `guest/elf-tests` holds the ELF to them, with two
tests that cover different halves, and both are the condition for publishing an aggregator
id:

- **`tests/halt.rs` reads the ELF.** The `COMMIT`, `COMMIT_DEFERRED_PROOFS` and `HALT` ecalls
  exist only as one straight run of eight, eight and one inside the SDK's halt, and no jump,
  call, branch or code address in the data leads into that run. This establishes one thing:
  a run that commits its output and halts has also committed a digest of claims. It does not
  establish that the digest is the one the claims were folded into, nor that `main` makes
  its claims at all: an aggregator that committed eight zero words, or whose `main` skipped
  its loop of claims, passes it. `tests/controls.rs` applies the check to copies of the
  aggregator ELF with a few instructions overwritten, each of which it must refuse; two of
  them run in the emulator to a successful halt with the honest statement and no digest of
  claims, which is the program the check is there to exclude.
- **The emulated chain test runs the ELF** (`tests/emulated.rs`, and
  `the_aggregator_elf_claims_each_leaf_once_and_in_order` in `tests/refusals.rs`). The digest
  the aggregator ELF commits at its halt must be the fold, in leaf order, of the leaf ELF's id
  with the SHA-256 of what each leaf ELF run committed. This is what shows that the digest
  holds the claims, each once and in order, under the id of the committed leaf.

`guest/build-elfs.sh` ends with both, so that a rebuild cannot pass without them.

A new program id also invalidates the example proofs shipped in `examples/*/proof/public`, each of
which is bound to the id it was made under. Regenerate them in the same change, with a `pico-lean`
that embeds the new guest: `examples/regen-proofs.sh` proves every example listed in
`examples/proofs.tsv` and replaces its proof. With a CUDA build, `PL_PROVE_ARGS=--gpu` makes
both proofs in about two minutes on one card. A shipped proof also goes stale when its example's
Challenge, another `.lean` file beside it except the proof file, its lakefile, `lean-toolchain` or
`lake-manifest.json` changes: `proofs.tsv` records a digest of those files for each proof, and the
script writes it. `cargo test` fails when the id or any of those files changed. The matrix cases
EP fail when a proof no longer verifies: another id, another statement or another public
environment.

The second guest links the statement crate, the vendored nanoda and the SDK as well, so every such
change gives it a new id too; `guest/build-elfs.sh` rebuilds it with the other three, and its id
in the README changes with it. A change to `guest/conron` or to the pinned con-ron revision
changes only the second guest; one that changes what it accepts should bump `BINDING_VERSION`
(or `CONRON_COMMIT`). The second ELF also depends on the repository URL in
`guest/conron/Cargo.toml`: Cargo writes the crate's source paths into the ELF with a hash of
that URL, so the same commit taken from another URL gives another program id for the second
guest.

To move to another con-ron commit: set `rev` in `guest/conron/Cargo.toml` and `CONRON_COMMIT` in
`guest/conron/src/lib.rs` (a test holds them equal); run `cargo update -p con-ron-core` at the
repository root and in `guest`, which rewrites the two lock files; read the argument at
`GATED_NAMES` in `guest/conron/src/driver.rs` again against the new source (which jobs read the
pin list); run the crate's tests, the corpus tests included; rebuild the second ELF.

The README gives the four program ids and the three `checker_id`s: the single run's, which changes
with `GUEST_VERSION` and `NANODA_PATCH`; the second guest's, with `BINDING_VERSION` and
`CONRON_COMMIT` as well; and the split checker's, with `NANODA_PATCH`, `SPLIT_VERSION` and
`LEAF_SEALS_CHECKED_THEOREMS`. Update all seven together; the test
`the_readme_gives_the_ids_of_the_embedded_guests` fails until they are current.

The example proofs shipped in `examples/*/proof/public` are the default guest's: a change that
gives only the second guest a new id leaves them valid.

## Tests

- **CI:** `.github/workflows/ci.yml` runs on every pull request and push to `main`: rustfmt on the
  repository's own crates, clippy on the workspace with warnings refused, and the tests of the
  statement and conron crates. The rest of this list, the CLI's tests included, is run by hand.
- **Unit tests:** `cargo test` at the repository root runs the CLI's tests, the statement crate's
  tests (`guest/statement/src/tests.rs` and `guest/statement/tests/`, whose `upstream/` directory holds
  reproducers of nanoda upstream issues) and the tests of the prebuilt ELFs (`guest/elf-tests`,
  which run the guests in the emulator: give `--release`). One CLI test checks every shipped
  example proof against the program id the README states and against the recorded digest of its
  example's inputs. A test that needs generated exports or a proved split is ignored by default
  and says what it needs (the matrix, "Split proofs").
- **nanoda's own tests:** the vendored crate is not a workspace member, so `cargo test` at the
  root does not run `guest/vendor/nanoda_lib/src/tests/`; `src/tests/infer_let.rs` there is the
  only test of the shape of the types nanoda infers (`test_resources/InferLet`). Run them from
  the crate's directory, where cargo resolves them under the guest workspace:
  `cd guest/vendor/nanoda_lib && cargo test infer_let`. Without the filter, some of upstream's
  own tests fail in the vendored copy; they did before any change here.
- **The second checker:** `cargo test` also runs `guest/conron/tests/both.rs`. Of the twelve
  inductive blocks of `guest/statement/tests/upstream` that Lean's kernel refuses, con-ron
  refuses nine for the block itself, among them the five that the vendored nanoda alone
  accepts, and three because their exports carry no recursors. The second guest's check accepts
  the valid exports of that directory and of `guest/conron/tests/fixtures`. Further tests run
  it with a public environment (only the private record's job runs; a false public claim is
  refused by the default check; a `Quot` record of the wrong kind is refused), compare the two
  readers record by record, and hold the eleven pin-list names to con-ron's own lists.
  `guest/conron/tests/corpus.rs` (ignored by default) runs over a directory of exports: the empty
  pin list against con-ron's embedded one, the binary reader against con-ron's parser, and
  whole-file verdicts against a table.
- **Test matrix:** [`tests/MATRIX.md`](tests/MATRIX.md) lists every positive and negative case and
  the layer that must reject it; `tests/run_matrix.sh` drives them through the CLI and needs a
  `pico-lean` built with `--features test-faults` (below). `PL_CHECKER=both` runs the same cases,
  except EP, against the second guest.
- **Accepted proofs, per checker:** `tests/run_features.sh` (dry runs only).
- **Files named on the command line:** `tests/run_named_files.sh` (no proof) holds that the
  Challenge and the proof file are built and exported as the files given, whatever else in the
  Lake workspace carries their names. See "Files named on the command line" in the matrix.
- **The proof of an earlier run:** `tests/run_earlier_proofs.sh` (no proof is made) starts
  `prove` and `aggregate` on output directories whose `public/` holds a shipped proof, and
  holds that a run refused at its start leaves the proof there and that any other run moves
  it under `private/earlier/`, where it still verifies. See "The proof of an earlier run" in
  the matrix.
- **The environment comes from the sources:** `tests/run_environment.sh` (no proof; needs
  `lake`, `git`, `curl` and `tar`) holds the root and the statement to those of the pinned
  sources against compiled files that are planted, left behind, tracked by a dependency's
  repository or forged, and against an edited dependency. See "What an export reads" in the
  matrix.
- **Split proofs:** `tests/run_split.sh` drives `prove --execute-only` with and without
  `--split`, `prove-leaf --execute-only` and the refusals of `prove-leaf` and `aggregate` on the
  two small examples (natively and with the guests in the emulator, no proof; needs the
  `test-faults` build; run it with `NO_SKIP=1`). `tests/run_split_prove.sh` makes real proofs of
  `examples/quick` in two leaves and gives the aggregator wrong leaf proofs (a build with
  `test-faults`; about 45 minutes on a 64-thread CPU host, or on the cards of a `cuda` build
  with `PROVE="--gpu"`); its last case
  runs the unit tests that need real leaf proofs (`PICO_LEAN_PROVED_SPLIT`). The rules are in
  the CLI's unit tests (`split::tests`, `cutter::tests`, `leaf::tests`, `onerun::tests`). See
  "Split proofs" in the matrix.
- **Groth16:** `tests/run_groth16.sh` (slow; builds `pico-gnark` unless a backend is set).
- **PLONK:** `tests/run_plonk.sh` (slow; the same backend; makes the unsafe test SRS and keys
  from it). With the default guest both also prove `quick` in two leaves and wrap the
  aggregator's proof under the same keys, and hold what a verifier who gives both program ids
  accepts and refuses.
- **Recorded roots:** `python3 env-roots/check.py` recomputes every root in
  `env-roots/roots.json` from a clean copy of its project. It needs a `pico-lean` installed
  from this checkout, elan and network access, and takes about 22 minutes, 24 GB of disk and
  16 GB of memory on a 124-core server, 7 to 9 minutes of it each of the two entries on all of
  Mathlib (`elliptic-logarithm-search`, `ecdlp-sqrt12-search`). Named, the other five (`quick
  lean-core-std lean-core-lean sum-list-reverse ethlib-nonce-reuse`) take about 6 minutes (13 when
  first recorded) and 9 GB; `--core`: 3 minutes. `--inputs-only` needs none of them and compares the recorded
  inputs with the checkout. Run it after changing an example or the toolchain pin, and the full
  check after changing the digest or tree code.

### Test faults

A `pico-lean` built with `--features test-faults` accepts `prove --fault <kind>:<arg>`
(repeatable), so a negative case can reach the guest instead of being refused by the host;
`prove-leaf` and `aggregate` take the kinds that concern leaf proofs. Without
the feature, `--fault` is hidden and refused. The kinds (`witness.rs`):

| Kind | Effect |
|---|---|
| `env-root:<hex32>` | send another public-environment root in the request |
| `whitelist-add:<axiom>` | add an axiom from the export to the request's whitelist |
| `claim-private:<name>` | move a public entry to the private list with an empty non-membership proof |
| `claim-public:<name>` | move a private entry to the public list with a dummy membership proof |
| `bad-member-path:<name>` | flip a bit in a public entry's Merkle path |
| `nonmember-gap:<name>` | give a private name two bracketing leaves that are not adjacent |
| `dup-member:<name>` | duplicate a public entry |
| `forge-env:<ndjson>` | build a consistent forged public environment (the real leaves with their own flags, plus every declaration of the given export marked axiom-clean) before pruning |
| `force-private:<name>` / `force-public:<name>` | skip pruning and host policy; send the whole export with the named declarations forced private (empty proof) or public (real path) |
| `raw-export:<ndjson>` | as `force-private` / `force-public`, but the guest gets that file's records unpruned and unparsed, only encoded to its binary form; the witness still comes from `--export` |
| `no-expect:` | the target need not be in the Challenge: `prove` skips the expected statement and reports what the guest committed (`--execute-only --skip-precheck` only) |
| `precheck-hang:` | make the precheck child echo its input to its log and never return, to exercise `--precheck-timeout` |
| `split-at:<p>,<q>,...` | check the proof in several parts with a new leaf at each of these positions of the private units, whatever the budgets say |
| `split-whole-reach:` | give every leaf all the declarations its units reach, not only those its checks look up |
| `leaf-witness-flip:<p>` | flip a byte of the witness of the leaf that starts at position `p`, after the host built it |
| `leaf-root:<n>=<file>`, `leaf-roots-swap:<n>,<m>`, `leaf-root-drop:<n>` | give the aggregator this file as the proof of leaf `n`, two leaf proofs exchanged, or one left out |
| `split-unchecked:own` | leave out pico-lean's comparison of the aggregator's claims with the leaf proofs, so that a wrong leaf proof reaches Pico, which has to refuse it |
| `one-run-rows:<units>` | choose between one run and several parts as if the limit of global rows of one proof were this many units |
| `one-run-band:<low>:<high>` | take this band, in units, as the estimate of the global rows of one run, so that the run is counted |

Combined with `--export <ndjson> --skip-precheck --execute-only`, these drive the "B" and "G" cases
of the matrix.

## Adding an example

1. Make a lake project pinned to `leanprover/lean4:v4.36.0`, with `Challenge.lean` (the statement,
   proof `sorry`) and `MyProof.lean` (the same theorem, proved) as modules of a `lean_lib`. Put
   definitions the statement uses in a module both files import, as `sum-list-reverse` does with
   `Defs.lean`. For lake dependencies, pin them in `lake-manifest.json`.
2. Run `pico-lean prove … --execute-only` and check `matches the challenge's: true` and the chunk
   count; then a full `prove` and `verify`.
3. Add a row to the README's example table and, once measured, to its cost table.
4. Add an entry to `env-roots/roots.json` with the example's `name`, `project`, `challenge`,
   `public_modules` and, under `local_sources`, the names of the project-local modules the
   Challenge imports and of their lakefile. `python3 env-roots/check.py --entry <name>` prints
   the entry completed (root modules, package revisions, hashes, leaf count, root, command).
   Paste it, then run `python3 env-roots/check.py <name>`.
5. To ship a proof of it, add a line to `examples/proofs.tsv` and run
   `examples/regen-proofs.sh <example>`.
