# pico-lean

`pico-lean` proves, with the [Pico](https://github.com/brevis-network/pico) zkVM, that a publicly agreed Lean 4 theorem has a
proof accepted by a Lean kernel checker ([nanoda_lib](https://github.com/ammkrn/nanoda_lib)) running
inside the Pico RISC-V guest. The prover keeps the Lean source, the proof terms and any private
helper lemmas on their own machine. The verifier receives a succinct proof and a short public
statement, and checks them against their own copy of the theorem statement.

**Two kernel checkers.** `pico-lean` ships two guest programs, built on two Lean kernel checkers
written independently of each other. The default guest checks a proof with nanoda_lib. The second
guest, which `--checker both` selects, first checks every private declaration with
[con-ron](https://github.com/leanprover/con-ron) and then runs the whole check of the default
guest, so a proof passes only if both checkers accept it. See [Two checkers](#two-checkers).

```mermaid
flowchart LR
    P["Private proof<br/>(Lean export)"]

    subgraph D["Default guest"]
        N1["nanoda_lib<br/>checks every private declaration"]
    end

    subgraph B["Second guest: --checker both"]
        C["con-ron<br/>checks every private declaration"]
        N2["nanoda_lib<br/>the whole check of the default guest"]
        C --> N2
    end

    P --> N1
    P --> C
    N1 --> S1["Statement committed<br/>if nanoda accepts"]
    N2 --> S2["Statement committed<br/>only if both accept"]
```

By default, the proof ends at **COMPRESS** and `pico_verifier::verify_compress` checks it.
**COMPRESS provides no zero-knowledge guarantee.** Both parties can opt into the
[Groth16 wrap](#optional-groth16-wrap) or the [PLONK wrap](#optional-plonk-wrap) with gnark. Read
[Security and limitations](#security-and-limitations) before relying on any mode.

> Test-only proof of concept. Do not use it where a forged or leaking proof costs anything.

**Start here.**

- To prove a theorem of your own, a large one included: [PROVING.md](PROVING.md), a guide in
  seven steps.
- To verify a proof, starting with the example proofs shipped in this repository:
  [VERIFYING.md](VERIFYING.md).
- For the components, data formats and trust assumptions: [ARCHITECTURE.md](ARCHITECTURE.md).

## How it works

1. The prover and the verifier agree on `Challenge.lean` (the theorem statement with proof `sorry`).
2. The prover runs `pico-lean prove`. It builds the project with `lake`, exports the theorem and its
   dependency closure with Lean's built-in `leanexport`, and splits that closure. Declarations of
   the **public environment** (see below) keep only what the guest needs (types, definition
   values, inductive structure; public theorems lose their proofs): the guest recomputes each one's
   digest and checks it by Merkle proof against the public-environment root. Everything else is
   private. A native precheck runs the guest's own checking code. Then, inside the guest, nanoda
   checks every private declaration, public ones are loaded by Merkle proof without re-checking,
   the theorem's statement digest and the axiom whitelist (`propext`, `Classical.choice`,
   `Quot.sound`) are enforced, and a `PublicStatement` is committed. The prover produces a
   COMPRESS proof by default, a Groth16 proof with `--groth16`, or a PLONK proof with `--plonk`.
3. The verifier runs `pico-lean verify`. It pins the guest program id, verifies the selected proof,
   recomputes the whole expected `PublicStatement` from **their own** `Challenge.lean` and **their
   own** export of the public environment, and requires the committed bytes to be exactly that.

**The public environment** is the transitive import closure of `Challenge.lean` (including Lean's
`Init`), plus any module named with `--public-module M` (repeatable) that **both** sides pass. Its
Merkle root is part of the public values, so if the two sides disagree (another list, another
Challenge) verification fails with exit 5. It is always one consistent Lean environment, because
the Challenge itself compiles. Library lemmas your proof uses from outside that set are not public:
they are exported with your proof and checked privately in the guest, which costs more cycles. Add
their modules with `--public-module` to avoid that.

The verifier, not the prover, decides the `--public-module` list. Every module added is trusted
wholesale: its theorems are taken as true and not re-checked in the guest. So add only modules you
have locally and trust, pinned to a commit (for example EthLib at a fixed revision). Public
declarations are trusted because the verifier's own Lean build kernel-checked them; if you fetch
prebuilt Mathlib `.olean` files with `lake exe cache get`, you trust that cache instead. For the
strictest check, build the dependencies locally from source.

Example: the `ethlib-nonce-reuse` Challenge imports `EthLib.Cryptography.Proofs.Secp256k1.Inverse`,
and the proof rewrites with `Fn.toZMod_inv` from that same module, so the lemma is public and no
flag is needed. Had the proof used a lemma from a module the Challenge does not import, both sides
would name that module:

```sh
pico-lean prove NonceReuseCost/MyProof.lean --theorem nonceReuse_gives_key_cost \
  --challenge NonceReuseCost/Challenge.lean \
  --public-module EthLib.Some.Other.Module --out out
pico-lean verify out/public --theorem nonceReuse_gives_key_cost \
  --challenge NonceReuseCost/Challenge.lean \
  --public-module EthLib.Some.Other.Module --vkey 0x…
```

## Prerequisites

| | Prover | Verifier |
|---|---|---|
| OS | Linux x86_64 or macOS on Apple silicon. GPU proving: Linux, NVIDIA GPU, CUDA Toolkit | Linux x86_64 or macOS on Apple silicon |
| Lean | [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.36.0` | same |
| Rust | [rustup](https://rustup.rs) with `nightly-2026-09-27` | same |
| Memory | Depends on the proof; see [Expected cost](#expected-cost) and [Memory](#memory) | a few GB |

Only Lean **v4.36.0** is accepted: its built-in exporter writes export format 3.1.0, the only format
the guest accepts. A project whose `lean-toolchain` pins anything else is refused.

On a fresh machine, install Rust (skip if rustup is installed) and Lean (skip if elan is
installed), put both on `PATH` in this shell (the installers add this to your shell profile for
later shells), and install the two toolchains:

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain none
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
source "$HOME/.cargo/env"; source "$HOME/.elan/env"

elan toolchain install leanprover/lean4:v4.36.0
rustup toolchain install nightly-2026-09-27
```

## Install

`pico-lean` depends on the Pico prover and verifier by git revision (`pico-lean/Cargo.toml`), the
same revision the guest is built with (`guest/Cargo.toml`). From the root of this repository:

```sh
cargo install --locked --path pico-lean
pico-lean vkey
```

`pico-lean vkey` prints the guest program id; compare it with the one below.
The binary embeds the prebuilt guest ELF committed at `guest/elf/pico-lean-guest.elf`.
Its program id is:

```
0x62e6f2ed1e4237ca6b833ee251686eb51a9599a852b1401620bbcfbc583608c6
```

This id is for this ELF; recheck it after rebuilding the guest (see below).

It also embeds the second guest, `guest/elf/pico-lean-guest-both.elf`, which `--checker both`
selects (see [Two checkers](#two-checkers)). `pico-lean vkey --checker both` prints its program id:

```
0x2f060be96c39c95e0feaf01d61daad377ed726876d2671982ce8cef91df3ca27
```

A proof made in several parts is verified under the aggregator's id, which
`pico-lean vkey --program agg` prints (`--program leaf` prints the leaf's, which the aggregator
claims and no verifier pins):

```
0x682d1ca97b8b5f7a6de5f0234555db960194ddb73ab33e9337032b5969f476df
```

### Do I need to install Pico?

No, not to prove or verify: the Pico SDK is linked into `pico-lean`, and the guest ELFs are embedded.

You need Pico's CLI and guest toolchain only to rebuild the guest ELFs from source, for example to
confirm that the committed ELFs and their program ids match the source. There are four, in
`guest/elf/`: `pico-lean-guest.elf`, which checks a proof in one run, `pico-lean-guest-both.elf`,
the guest of `--checker both`, and the two programs of a proof made in several parts,
`pico-lean-leaf.elf` and `pico-lean-agg.elf`. They need the CLI from the pinned Pico revision and
its guest toolchain `pico-4e34c34`.

`cargo pico install` deletes every other Pico guest toolchain under `~/.pico/toolchains`,
whatever `RUSTUP_HOME` is. If you use other Pico versions, back that directory up first.

```sh
cargo install --locked --git https://github.com/brevis-network/pico --rev 4354494d08828fe2103bfbc769b1c9424496d213 pico-cli
cargo pico install

guest/build-elfs.sh --check        # rebuilds the four ELFs; fails if one differs from the committed file,
                                   # then runs the tests of the ELFs (a few minutes)
pico-lean vkey                     # the id of the default guest
pico-lean vkey --checker both      # of the second guest
pico-lean vkey --program leaf      # and of the other two (`--program agg`)
```

The script builds the leaf first, writes its program id into the aggregator's source
(`guest/agg/src/leaf_id.rs`; the aggregator accepts proofs of that program only), then builds the
aggregator, the single-run guest and the second guest. It asks `pico-lean vkey --elf` for the id,
so install `pico-lean` first. With `--check` it also fails if that id or `guest/Cargo.lock` is not
the committed one. In both modes it ends with `cargo test --release -p pico-lean-elf-tests`. With
`--elf`, `vkey` says on stderr which of the two embedded single-run guests the file is, if either.

The guests depend on `pico-sdk` by git revision, so the ELFs do not depend on where the checkout
lives or on the Cargo home; the second guest takes `con-ron-core` by git revision in the same way.
The committed ELFs reproduce byte for byte on Linux x86_64; a build on macOS currently gives
different ELFs and program ids, so check reproducibility on Linux. To use rebuilt ELFs, run the
script without `--check` and reinstall `pico-lean`.

## Quick start

`examples/quick` proves a one-line theorem (`Quick.eq_chain : a = b → c = b → a = c`) through the
whole pipeline, including a private helper lemma. Its guest run is about 1.0M cycles (one chunk),
so proving costs only the fixed overhead of a COMPRESS proof.

```sh
cd examples/quick
```

1. Dry run: build, export, native check, guest execution. No proof. Under a minute the first
   time (the public environment is exported and cached), a few seconds afterwards.

   ```sh
   pico-lean prove MyProof.lean --theorem Quick.eq_chain --challenge Challenge.lean \
     --out out --execute-only
   ```

   Expect "executed: 966984 cycle(s) in 1 chunk(s)" and "matches the challenge's: true",
   after the precheck's "estimate: guest heap 1 of 1909 MiB; about 1.4M cycles, 1 chunk(s)"
   and the line that states the choice, "choice: one run, on the estimate: ...".

2. Full proof to COMPRESS (see Expected cost).

   ```sh
   pico-lean prove MyProof.lean --theorem Quick.eq_chain --challenge Challenge.lean --out out
   ```

3. Verify, as the verifier would, from Challenge.lean and out/public only.

   ```sh
   pico-lean verify out/public --theorem Quick.eq_chain --challenge Challenge.lean \
     --vkey "$(pico-lean vkey)"
   ```

Run step 1 before any proof: it confirms the guest accepts your proof, and the chunk count it
prints is what drives proving time and memory. A proof too large for one run (its heap, or Pico's
bound on the global rows of one proof) is proved in several parts, by `prove`'s own choice, to
one proof whose program id is the aggregator's (see
[Proofs too large for one run](#proofs-too-large-for-one-run)).

For the second guest, add `--checker both` to all three commands and give `verify` the second
program id:

```sh
pico-lean prove MyProof.lean --theorem Quick.eq_chain --challenge Challenge.lean \
  --out out-both --checker both --execute-only
pico-lean prove MyProof.lean --theorem Quick.eq_chain --challenge Challenge.lean \
  --out out-both --checker both
pico-lean verify out-both/public --theorem Quick.eq_chain --challenge Challenge.lean \
  --checker both --vkey "$(pico-lean vkey --checker both)"
```

The first command is the dry run. Expect "executed: 3127436 cycle(s) in 1 chunk(s)" and "matches
the challenge's: true", after the precheck's "estimate: guest heap 1 of 1907 MiB; about 8.3M
cycles, 2 chunk(s)".

## Examples

All under `examples/`. Each is a lake project with `Challenge.lean` and `MyProof.lean`.

| Example | Theorem (`--theorem`) | Dependencies | What it shows |
|---|---|---|---|
| `quick` | `Quick.eq_chain` | Lean core | Smallest end-to-end run: a private helper, a public theorem loaded by Merkle proof |
| `sum-list-reverse` | `Bar.sumList_reverse` | Lean core | A public definition shared through `Defs.lean`, private lemmas, `decide` |
| `ethlib-nonce-reuse` | `nonceReuse_gives_key_cost` | EthLib, Mathlib | One procedure of at most 7 scalar-field operations returns the private key from any two valid ECDSA signatures that share a nonce and sign different message hashes. The procedure model `Prog`, with its value and cost, is public in `Defs.lean`, so the verifier needs that file too |

`quick` and `sum-list-reverse` ship a proof of their theorem in `proof/public/`, which
[VERIFYING.md](VERIFYING.md) verifies without proving anything. Only the examples that depend on
Lean core alone ship a proof: every change of the guest program makes them again, and those two are
cheap to remake. An example with external dependencies, such as `ethlib-nonce-reuse`, comes as
source only, with a README that says how to prove and verify it.

`ethlib-nonce-reuse` downloads Mathlib's prebuilt files: run `lake exe cache get` in the example
first (about 9 GB of disk). Only the ~40 EthLib modules it imports are then built from source, in
under a minute. On Linux, raise the open-file limit first (`ulimit -n 65536`); with the common
default of 1024, `cache get` fails with "No file descriptors available (os error 24)". Its sources
live in a subdirectory, so from the root of the checkout the commands are:

```sh
cd examples/ethlib-nonce-reuse
ulimit -n 65536
lake exe cache get
pico-lean prove NonceReuseCost/MyProof.lean --theorem nonceReuse_gives_key_cost \
  --challenge NonceReuseCost/Challenge.lean --out out --execute-only
```

## Expected cost

Reference values measured on a shared machine; expect them to vary. `-` means not measured yet.

| Example | Guest cycles (2^23 chunks) | CPU prove: time, peak memory | Single-GPU prove: time, host / GPU memory | Verify |
|---|---|---|---|---|
| `quick` | 0.97M (1) | ~12 min, ~35 GB | 34 s, 25 GB / 29 GB | ~1 s, 0.9 GB |
| `sum-list-reverse` | 92.4M (12) | ~20 min, ~272 GB | 52 s, 28 GB / 29 GB | ~1 s, 0.9 GB |
| `ethlib-nonce-reuse` | 278M (34) | - | ~5 min, 37 GB / 29 GB | ~6 s, 2.6 GB |

Machines: CPU on a 124-core x86 server at concurrency 4 (now the default only from 284 GiB of RAM;
see [Memory](#memory)); GPU on an RTX 5090 32 GB. The prove times and memory come from an earlier
guest build that ran more cycles on these examples, so they are upper bounds: with the present
guest, a CPU proof of `quick` took 2 min 53 s and 20 GiB on a 192-core server at concurrency 4.
GPU memory stays about 29 GB whatever the chunk count; CPU memory grows with concurrency, about
85 GiB at concurrency 1. The `ethlib-nonce-reuse` GPU time includes about 2.5 minutes of first
public-environment export and precheck.

With `--checker both` the guest runs longer, because con-ron checks every private declaration
before nanoda does:

| Example | Default guest: cycles (2^23 chunks) | `--checker both`: cycles (2^23 chunks) |
|---|---|---|
| `quick` | 0.97M (1) | 3.13M (1) |
| `sum-list-reverse` | 92.4M (12) | 158M (19) |
| `ethlib-nonce-reuse` | 278M (34) | 438M (54) |

Proving time follows the chunk count. A CPU proof of `quick` with `--checker both` took 3 min 12 s
and peaks at 23 GiB, against 2 min 53 s and 20 GiB with the default guest (192-core server,
concurrency 4).

Verify times assume the public environment is cached. The first run for a project also builds that
cache: under a minute and about 1 GB for Lean core only; a few minutes and about 5 GB for
`ethlib-nonce-reuse` (about 305,000 public leaves: EthLib plus the Mathlib modules its Challenge
imports). [VERIFYING.md](VERIFYING.md) has the verifier's costs.

On a 24 GB Apple Silicon Mac, use `--execute-only` and `verify` only. A full proof needs a Linux
host with about 72 GB of RAM or more (below 95 GiB `prove` picks 2^22 chunks, which peak at about
61 GiB at `--concurrency 1`), or a Linux host with an NVIDIA GPU; a 24 GB machine swaps heavily.
See [Memory](#memory).

## Two checkers

`pico-lean` ships four guest programs. Two check a proof in one run, and `--checker` selects
one of them, on `prove`, `verify`, `statement` and `vkey`. The other two are the leaf and the
aggregator of a proof made in several parts ([below](#proofs-too-large-for-one-run)),
which `vkey --program` names; the verifier of such a proof pins the aggregator's id:

| `--checker` | A private declaration must be accepted by | Program id | `checker_id` in the statement |
|---|---|---|---|
| `nanoda` (default) | nanoda | `0x62e6f2ed1e4237ca6b833ee251686eb51a9599a852b1401620bbcfbc583608c6` | `0x5184c959555e1023cf918bc866799612530d59893fe6a5fb2402732d7134800a` |
| `both` | con-ron and nanoda | `0x2f060be96c39c95e0feaf01d61daad377ed726876d2671982ce8cef91df3ca27` | `0xb8e1d78b39158093353284d9ac539d0c2ba7b05e270fa41e1ffbe916ec98a480` |
| `--split` (`vkey --program leaf`) | nanoda, with a checked private theorem sealed from then on | `0x35dcbcfe2f8f606a1e9a66d0317dac625226cf74393a7a334239c2b9464bf6cd` | none: a leaf commits the record of its check |
| `--split` (`vkey --program agg`) | each leaf it claims, with the id above | `0x682d1ca97b8b5f7a6de5f0234555db960194ddb73ab33e9337032b5969f476df` | `0x7fc57b5857059e57a84d775e7072a037c7a898d70ad43d2c640de686ba360d4d` |

A proof made in several parts commits the statement the single run commits for the same
theorem, with the last `checker_id` in place of the first: the leaf seals a checked private
theorem, and the single run does not, so the two are not the same check. They differ by that
one rule, in both directions: a proof that needs an earlier private theorem's proof unfolded
passes in one run and is refused in every cut, and a check that fails only where such a proof
is unfolded passes in a cut and is refused in one run (see "Proofs too large for one run").

The second guest first checks every private declaration, and every `Quot` record of the export,
with [con-ron](https://github.com/leanprover/con-ron), a Lean kernel checker written independently
of nanoda (its `con-ron-core` crate, a dependency pinned to commit `204009c`). Then it runs the
whole check of the default guest, unchanged: witness, policy, statement digest and nanoda. It
commits a statement only if both pass. So it accepts nothing the default guest refuses, and its
statement carries its own `checker_id`.

Prover and verifier choose the same checker, and the verifier pins that guest's id. A proof that
is for the other guest than the one `--vkey` names is refused with exit 3, for COMPRESS and for
Groth16, and the message names the guest the proof is for. If the proof is for the guest `--vkey`
names and `--checker` names the other one, the result is exit 1, and the message says that the
two arguments disagree.

**What it adds.** Every private declaration passes two independently written checkers, and
con-ron's verdict depends neither on the default guest's staging rule nor on nanoda.
`guest/statement/tests/upstream` holds twelve private inductive blocks that Lean's kernel
refuses. The default guest refuses all twelve; five of them it refuses by its staging rule alone,
because the vendored nanoda accepts them. con-ron refuses nine of the twelve for the block
itself, those five included, before the staging rule and nanoda run
(`guest/conron/tests/both.rs`). The exports of the other three carry no recursors for the block,
which con-ron requires, and it refuses them for that.

**What it costs.** About 2M cycles of fixed cost, 2M more when the export has `Quot` records, then
con-ron's check of each private declaration on top of nanoda's. That is 1.5 to 5 times the
default guest's cycles, the higher figures for proofs of a few million cycles (see
[Expected cost](#expected-cost)), and about 3 GiB more memory on a one-chunk CPU proof. The second
ELF has three times the code of the first.

**What it refuses.** Everything the default guest refuses, and every proof con-ron does not
accept. con-ron never unfolds the proof of a theorem, so a proof that checks only by reducing the
proof of a private theorem is refused; `decide` or `rfl` through recursion on a private
`Acc`-like proof is an example. Of the twenty proofs in `tests/fixtures/lean/Features`, all of
which Lean accepts, the default guest accepts 18 and the second guest 17
(`tests/run_features.sh`). No zkVM proof is made for a refused Lean proof, and the dry run
(`--execute-only`) shows the refusal before any proving.

**What con-ron's own theorem covers.** con-ron comes with a consistency theorem proved in Lean.
The theorem is about con-ron's own driver, which reads an NDJSON export, checks every record of
it and uses con-ron's embedded pin list. The second guest calls con-ron's check on the private
declarations and the `Quot` records only, with an empty pin list and its own reader of the binary
export, so the theorem does not cover the second guest. The second guest's guarantee is the
default guest's, with one more condition: con-ron at `204009c` accepted every private
declaration. [ARCHITECTURE.md](ARCHITECTURE.md#the-second-guest) has the details.

## Prover

[PROVING.md](PROVING.md) takes a theorem of your own through these steps one at a time; this
section is the reference.

Your proof lives in a lake project pinned to v4.36.0, next to the agreed challenge:

```
MyProject/
  lean-toolchain        # leanprover/lean4:v4.36.0
  lakefile.toml         # Challenge and MyProof are modules of a lean_lib
  Challenge.lean        # theorem Foo.my_add_comm (a b : Nat) : a + b = b + a := by sorry
  MyProof.lean          # the same theorem, proved; private helpers allowed
```

```sh
cd MyProject
pico-lean prove MyProof.lean --theorem Foo.my_add_comm --challenge Challenge.lean --out out
```

Building the Challenge runs its code on your machine: Lean executes `#eval`, `initialize`, custom
`elab`/macros and the lakefile, which can read `MyProof.lean` or `out/private/`. Read a challenge
you did not write (and the local modules it imports) as code before building it. Never pass a
`--public-module` that is one of your private modules: its declarations would be hashed, unsalted,
into the public-environment root. Prove only with the embedded guest or an `--elf` whose
`pico-lean vkey` you checked. With `--checker both` every step below is the same, with the
second guest and its check in the precheck (see [Two checkers](#two-checkers)).

Steps, in order:

1. Refuse to start if any Pico debug variable that dumps witness data is set
   (`MLE_REC_EMULATE_DUMP`, `DEBUG_MEMORY_EVENTS`, `DEBUG_LOCAL_MEMORY`, `LOG_SYSCALLS`,
   `MLE_RECORD_DIGEST`, `MLE_LEDGER`, `MLE_HEIGHTS`, `MLE_SPANS`, `BYTE_TRACE_DEBUG`, `RUST_LOG`,
   any name containing `DUMP`, …).
2. `lake build` the proof's module and the Challenge's module, then `leanexport` the theorem's
   closure from each.
3. Export the public environment (first run only; cached under `$PICO_LEAN_CACHE`, else
   `$XDG_CACHE_HOME/pico-lean`, else `~/.cache/pico-lean`; keyed by the `pico-lean` binary itself,
   toolchain, `lake-manifest.json`, module list and the compiled modules of the project and its
   path dependencies, so a rebuilt `pico-lean` exports afresh). Edits inside `.lake/packages` are not
   tracked: after changing them, pass `--refresh-env`.
4. Split the closure for the guest and run the native precheck. It replays the check's memory
   requests through a model of the guest's allocator; if the guest would run out of heap, it
   stops before the guest runs, and the proof is checked in several parts instead (see
   [Proofs too large for one run](#proofs-too-large-for-one-run); with `--split never` or
   `--checker both` nothing is proved, and `--ignore-heap-estimate` runs the guest anyway).
   One case is refused at once in every mode: a single declaration whose own check needs
   more than the whole heap, which no cut can help (see
   [Security and limitations](#security-and-limitations)).
   Otherwise it prints the estimated guest heap, cycles and chunks, and a rough proving time.
   The heap limit gates one run, and so do the run's global rows. Whether one run holds them is
   settled before anything is proved: on the estimate where it decides, and where it does not,
   by running the guest once in the emulator, which counts them exactly (the three cases are
   in [Proofs too large for one run](#proofs-too-large-for-one-run)). The
   cycle estimate is a guide and decides nothing by itself. It was fitted to the default guest
   on an earlier version of the checker and is to be fitted again. `--execute-only`
   prints no proving time, and `--skip-precheck` no estimate. The precheck is stopped after 30
   minutes (`--precheck-timeout <SECONDS>` changes the limit); `prove` then fails and nothing is
   proved.
5. Draw a fresh 32-byte salt from the OS RNG and prove in Pico whitelist mode. By default,
   stop at COMPRESS and check the result with `verify_compress`. With `--groth16` or `--plonk`,
   continue through wrap and check the final gnark proof. Every mode checks the committed
   statement against the challenge before writing public files.

`--execute-only` stops after running the guest once, without proving. It writes
`out/public/committed.bin` and `statement.json` even when the statement does not match the
challenge's (it prints `matches the challenge's: false`), and no `proof.bin`, so its `out/public/`
cannot be verified. Where the run was counted in the emulator, that run is the dry run: the
guest is not run a second time, and the line `global rows of this run: ...` gives the exact
count. A dry run that did not count says so, and why.

**Default output**

```
out/public/    proof.bin  bundle.bin  committed.bin  statement.json   <- send this directory
out/private/   exports, guest input, lake/precheck/prove logs          <- never send
```

`statement.json` is informational; `verify` ignores it.

`prove` writes into an empty `public/` (after removing the files of an earlier run). A proof made
in one run never writes into a file that is already there, and before it tells you to hand the
directory over it checks that `public/` holds exactly the files above, with the bytes it wrote,
and nothing else: building the Challenge runs its code on your machine, and that code could have
written there. The check is made once, at the end: it does not see what a program still running
writes afterwards. If `prove` ends with an error, do not send the directory as it is. One such
error leaves a finished proof: other files beside the run's own in `public/`, which a file manager
can leave too. Its message names them, says that the run's files are complete, and says how to
finish. A proof made in several parts is written and checked the same way, by `prove` and by
`aggregate`. `aggregate` starts on `public/` as `prove` does: it removes the files an earlier run
of this tool left there, whichever they are, and does not run while anything else is in it.

The guest's own stdout/stderr goes to `out/private/prove.log`, not the terminal. `private/` holds
your proof in clear: keep it or delete it, but never share it. `prove` makes it readable by its
owner alone, and `prove-leaf` and `aggregate` set that again, so a directory copied to another
machine is closed before anything is written into it. The salt of an unsplit run is not
written anywhere.
Errors from building, exporting or splitting your proof, the precheck and the guest can quote
private source or declarations; they go only to the logs in `private/`. Do not forward error output
or logs to the verifier.

### Proofs too large for one run

One run of the guest is limited: about 1.9 GiB of heap, and Pico's bound on the rows that tie
the chunks of one proof together (the global rows), which this guest reaches somewhere between
6 and 20 G cycles, depending on what the proof does. A larger proof is proved in several parts,
which `prove` chooses by itself (the options are below): **leaves**, each a run that checks a
consecutive segment of the private
declarations and takes the earlier private declarations it uses as assumed, and one
**aggregator** run that ties the leaves together and commits the statement the single run
commits, with the split checker's `checker_id` in place of the single run's (see
[Two checkers](#two-checkers)). The result is one proof, verified in one step: this is the way
to prove a large proof.

`prove` checks all parts first (below), runs each leaf's guest in the emulator for its exact
count of global rows, then proves them: every leaf to a proof of its
own, kept in the leaf's directory under `out/private/split/`, and the aggregator over those
proofs, to COMPRESS. `public/` then holds the same files as for an unsplit proof. **The program
id of such a proof is the aggregator's** (`pico-lean vkey --program agg`), not the single-run
guest's: `prove` prints it, and the verifier passes that id to `verify --vkey`. A leaf's proof
is private, like its input: it is a proof about a part of your Lean proof.

The two steps can also be run on their own, from what `prove ... --execute-only` (which
checks the parts, counts every leaf's global rows and proves nothing) or an interrupted `prove`
stored in `out/`:

```sh
pico-lean prove-leaf out     # every leaf that has no proof yet; --leaf N for one leaf
pico-lean aggregate out      # the aggregator over the stored leaf proofs; writes out/public
```

A leaf that already has its proof is skipped, so `prove-leaf` goes on where a run stopped, and
leaves can be proved one at a time and in any order. Before the aggregator is proved, each
stored leaf proof is held to what the aggregator will claim: a missing, stale or foreign file
is refused in seconds, by leaf.

Repeating `prove` on that directory does not go on with the run. It would plan the split again
and delete the leaf proofs made so far, so it is refused at its start, before anything is
changed, while a leaf proof is there. `prove-leaf` goes on. To plan again, give another `--out`
or remove `out/private/split`.

One `pico-lean` at a time works on an output directory. `prove` and `aggregate` hold it alone;
several `prove-leaf` share it, each proving other leaves: a leaf that another run is proving
is skipped, with a line. A run that cannot have the directory is refused at once and changes
nothing.

A leaf is proved only with its count of global rows: taken on the input in its directory, by
this leaf program, at the chunk size and for the GPU memory tier it is proved with, and
within the limit of one proof. `prove-leaf --execute-only` counts again, for the machine it
runs on. `--uncounted` proves a leaf that has no count at all; it does not admit a count of
another input, program, chunk size or tier. `prove-leaf` and `aggregate` prove at the chunk
size the split was planned at, unless `--chunk-size-log2` says another.

Pico cuts the records of some precompiles by the memory of the cards, in two tiers: 30 GiB or
more, and less. A count holds for one tier. A planning run counts for the 32 GB tier unless
`PICO_GPU_MEM=24gb` is set, and says which before it starts. A leaf counted for another tier
than the machine proves at is refused before it is proved, and
`pico-lean prove-leaf out --leaf N --execute-only` on that machine counts it for its cards.
For cards under 30 GiB, set `PICO_GPU_MEM=24gb` for the planning run as well, so that its
counts are the ones those cards need.

With `--groth16` or `--plonk`, `prove` wraps the aggregator's proof as it wraps one run's, under
the same keys, and `aggregate` takes the same options (see the two wrap sections below). The
leaves are proved as without a wrap. A build with `cuda` proves the leaves and the aggregator on
the GPU (`--gpu` on each command); what one build stored, the other proves from the same files.

- `--elf` names the single-run guest and is refused for a proof in several parts before any
  work: with `--split always` from the flags, otherwise as soon as the tool decides for several
  parts.
- `aggregate` takes `--gpu`, `--concurrency`, `--threads` and `--chunk-size-log2`, and the wrap
  options of `prove`. It has no `--emulation-workers`.

The options of `prove` for a proof in several parts:

- Without `--split`, and with `--split auto`, `prove` chooses between one run and several parts.
  A check that does not fit the guest's heap takes several parts. Otherwise the estimate of the
  run's global rows decides where it can. It is a band, and there are three cases:
  - even its high end is within the limit of one proof less a margin of 5%: one run;
  - even its low end is over the limit: several parts;
  - between the two, the single-run guest is run once in the emulator, which counts the rows
    exactly, at the chunk size and for the GPU memory tier the run would be proved with. One
    run if the count is within the limit, several parts if not.

  One line, `choice: ...`, says what was chosen, which case decided, and the figures: in the
  third case, the exact count. `--split never`,
  `--split always` and `--checker both` print no such line.
- `--split never`: one run or none. Nothing is refused on an estimate: wherever the estimate
  does not say that one run holds the proof, the run is counted, and a count over the limit
  ends `prove` before anything is proved, with the figure. `--checker both`, which has no leaf
  program, is treated the same, and is counted with its own guest.
- `--split always`: several parts whatever the size (testing).
- The count of a single run is kept in `out/private/emulated.txt` with what it was taken on:
  the input, the guest program, the chunk size and the memory tier. A proof in one run that had
  a count is made only on a count of exactly that; if the cards that prove are of the other
  tier, the run is counted again for them first. Counting takes several times as long as a dry
  run, and stops once the count has passed the limit.
- `--split-heap-mib N` (default 85% of the guest's heap): the heap budget of one leaf.
  `--split-cycles N` (no default): a cap on the predicted cycles of one leaf, for leaves
  smaller than the row limit allows.

A split run:

1. checks the whole proof natively once more, as the leaves check it (a checked private theorem
   sealed from then on), without a heap limit and on a deep stack. It measures every private
   declaration and records which declarations each check looks up (so it needs host memory
   beyond the guest's 1.9 GiB). A proof that needs a private theorem's proof unfolded is refused
   here, with the advice;
2. cuts the private declarations, in the order they are checked, into consecutive leaves. A
   leaf is filled until the high end of its estimated global rows reaches 95% of the limit, or
   its heap budget. A declaration that is over a budget alone gets a leaf of its own. A leaf's
   cost includes loading the public and assumed declarations it is given, so cutting finer
   than the limits need costs cycles;
3. prints the plan: per leaf its estimated cycles, chunks, guest heap and global rows. No name
   is printed, and no count of declarations: only a leaf that is one declaration over a budget
   is marked as one. The cut is in `out/private/split/plan.json`. The figures still describe
   your proof: its size, the number of leaves and, through the aggregator's cycles, roughly
   how many private declarations it has. Share the output only as you would share that;
4. builds every leaf's input: its own declarations, and of all the others only those its
   checks looked up in step 1, those of the names the checker treats specially (such as `Nat`,
   `String` and `List.cons`) and, for the leaf that proves the theorem, those its statement
   needs. It runs the leaf's check natively on that input under a model of the guest's heap,
   up to eight leaves at a time. A leaf that runs out of heap there is cut in two, and both
   halves go through this step again. One declaration that is over the heap alone cannot be
   proved in any cut: `prove` stops, and its name is in `out/private/split/failure.log`;
5. runs every leaf's guest in the emulator on the same input, with `--execute-only` and
   without. The guest must commit what the native check returned, and the run gives the leaf's
   **exact** global row count. A leaf over the limit is cut in two and both halves go through
   steps 4 and 5 again. One declaration that is over the limit alone cannot be proved in any
   cut: `prove` stops, and its name is in `out/private/split/failure.log`;
6. runs the aggregator's check over the leaves and requires the Challenge's statement.

```
$ pico-lean prove MyProof.lean --theorem Bar.sumList_reverse --challenge Challenge.lean \
    --out out --split always --split-cycles 20000000 --execute-only
...
each leaf's guest is run in the emulator, for its exact count of global rows on GPU cards of the 32 GB tier (PICO_GPU_MEM=24gb counts for cards under 30 GiB): 8 at a time, 4 row counter(s) each
...
estimate, in one run: guest heap 3 of 1909 MiB; about 91.4M cycles, 80.9M of it loading
split plan: 5 leaf run(s) and one aggregator run; a leaf is filled until the high end of its global rows reaches 95% of the limit, or 1622 MiB of heap, or 20.0M cycles
  leaf 1: about 12.4M cycles (11.4M of it loading), 2 chunk(s), guest heap 1 MiB, global rows estimated at 0.05% to 0.3% of the limit
  leaf 2: about 48.0M cycles (44.1M of it loading), 7 chunk(s), guest heap 4 MiB, global rows estimated at 0.2% to 0.8% of the limit (one declaration, over the budget alone)
  ...
  aggregator: about 0.5M cycles; its proof takes about 10 s more per leaf on a CPU host
  total: about 136.0M cycles, 125.1M of it the leaves loading their public and assumed declarations
  cycles are predicted from the native check, with constants measured on an earlier version of the checker: the present guests have run fewer on the proofs measured so far, and the emulator's count is what decides
...
5 of 5 leaf input(s) reduced to what their checks look up; 0 refused when reduced
leaf guests run in the emulator (no proof): 5 of 5
  leaf 1: 9.7M cycles in 2 chunk(s), global rows 3856 of 2076672 (0.2%)
  leaf 2: 44.7M cycles in 6 chunk(s), global rows 10744 of 2076672 (0.5%)
  ...
  the most global rows of a leaf: 0.5% of the limit; cycles from -33.6% to -8.5% against the prediction
...
checked in 5 leaf run(s) and an aggregator run, natively (0 refused when reduced; 5 leaf guest(s) run in the emulator): they accept a statement for `Bar.sumList_reverse`; matches the challenge's: true
```

**The estimate plans, the emulator decides.** The global rows of a run follow from the shapes
of its chunks, and no figure the native check gives bounds them: per million cycles they
differ severalfold from one proof to another, and the cycle prediction has an error of its
own. So the plan's figures are estimates, and nothing is refused on them: not on the rows, and
not on the heap, which the leaf's own check under the heap model settles (step 4). The count
of step 5 is Pico's own. It is exact for the leaf program, the input, the chunk size
(`--chunk-size-log2`; a run takes more rows at 2^22 than at 2^23) and the GPU memory tier it
was taken for, and it is kept in each leaf's directory with all four. Emulating a leaf with
the count is slower than emulating it alone; it needs no GPU, and a host emulates as many
leaves at once as it has 16 GiB of memory for, eight at most (fewer with a smaller
`--threads`). `prove-leaf --execute-only` emulates one leaf at a time.

**What a leaf is given.** A leaf holds the declarations it checks, and of everything else only
what its checks look up, and the declarations of the names the checker treats specially. That is
the prover's choice of input, as the whole export is. It cannot make a false statement accepted:
the leaf guest binds every declaration it is given, by a Merkle proof, by the list of what it
assumes, or by its own check, and the aggregator holds the lists together. Reducing a leaf's input
in this way changes nothing about what the leaf accepts: each of its checks does what it would do
if the leaf were given everything its declarations reach. (How a leaf differs from the single run
is another matter, in the list below.) A check depends on two things: the declarations it looks
up, and which of about thirty special names the export holds (the checker reads literals and
reduces arithmetic through them, and takes them from the export's table of names without a lookup:
it can open the literal `""` only while `Char.ofNat` and `List.cons` are names of the export). A
leaf holds every declaration its checks looked up in the check of step 1, which checks the whole
proof as the leaves do, and every special name's declaration the whole export holds, so each check
does what it did there. The leaf's own check on the reduced input runs before anything is proved.
Should it refuse the leaf all the same, the leaf is checked once more with everything its
declarations reach, and the run's summary counts such leaves: they load more than they need, and
the proof is checked as before. None is expected.

Splitting costs cycles: every leaf loads the public declarations and the assumed ones it is
given, and checks their Merkle proofs and digests again. On the example above, cut far finer than
it needs, the five leaves take 116 M cycles against 92 M in one run. Measured with an earlier build of this
checker, on a proof of 13,951 private declarations over Mathlib (`--split auto --execute-only` on a CPU host, 64
minutes, 23 GiB of host memory): 31 leaves, 222.7 G cycles counted in the emulator against an
estimated 207.9 G in one run; the largest leaf 9.7 G cycles, the most chunks of a leaf 1,184. The
same proof on the earlier, recursive checker took 176.1 G cycles in 32 leaves of at most 5.97 G
(about 712 chunks): that build's checker costs about 26% more cycles per declaration, in one
run as in a split. The row estimate of step 2 was calibrated on that earlier checker and runs
high on this one (leaves planned at 95% of the limit counted at most 66%), so leaves come out
larger in cycles than planned; `--split-cycles 6000000000` keeps every leaf at about 750 chunks
or fewer, as that earlier run's were. Recalibrating the estimate for this checker is left to do.

What the cut cannot do:

- A declaration that alone needs more than the guest's heap, or more global rows than one
  proof has, cannot be proved in any cut. `prove` stops with its name in
  `out/private/split/failure.log`. Neither is decided on an estimate: the heap by the
  declaration's own check under the heap model (already in the profile of step 1, which stops
  at a declaration whose check alone passes a whole heap), the rows by the emulator's count.
- A cut and one run differ by one rule, in both directions. In a leaf a private theorem counts
  as an axiom of its type as soon as it is checked, where the single run, like Lean's kernel,
  can still unfold its proof. A proof that needs that unfolding passes in one run and is
  refused in every cut; `prove` says so (`Why: ...`) and names the way out: state that theorem
  as a definition (`def`), whose value stays visible to the proofs after it. In the other
  direction, a check that fails only where the proof of an earlier private theorem is unfolded
  passes in a leaf and is refused in one run. What a leaf accepts in that case holds for any
  proof of the sealed theorem, so the statement it proves is true.
- Each leaf has its own salt. Unlike the salt of an unsplit run it is written to disk, with the
  leaf's other files under `out/private/split/`: it has to last until the aggregator has run.

### Optional Groth16 wrap

Only `--groth16`, `--plonk` and `plonk-srs` run [gnark](https://github.com/brevis-network/pico/tree/4354494d08828fe2103bfbc769b1c9424496d213/gnark), from the pinned Pico revision.
The default commands require no Go installation, Docker daemon, image or Groth16 keys. A CPU build can run the whole flow.
The CLI selects one Pico v3.3 entry point before proving. The default calls
`Prover::prove_to` with `Phase::Compress`. With `--groth16`, `Prover::prove_evm` takes the
same guest input and produces the wrap bundle in one run. No separate COMPRESS proof or
on-chain transaction is needed.

By default `--groth16` needs only Go 1.24 or later, a C compiler and the Rust toolchain
(rustup). pico-lean then uses `pico-gnark` from `PATH` or, failing that, builds it once from the
Pico source Cargo fetched for it (the `gnark/` directory and its field library of the pinned Pico
revision, the same revision as the linked prover). A `pico-gnark` on `PATH` is trusted and used
as is, whatever revision it was built from. The first `--groth16` run takes about a minute longer
and may download Go modules and crates. The build is cached under the pico-lean cache dir
(`$PICO_LEAN_CACHE`, else `$XDG_CACHE_HOME/pico-lean` or `~/.cache/pico-lean`) in `gnark/`, one
directory per source hash, with its log. A Pico bump builds again. pico-lean refuses to build from
a source directory owned by another user or writable by everyone.

To choose the backend yourself, set exactly one of these. Docker is never chosen otherwise.

- `PICO_GNARK_BIN`: a built `pico-gnark`. Build it from a Pico checkout at the pinned revision:

  ```sh
  git clone https://github.com/brevis-network/pico pico-gnark-src && cd pico-gnark-src
  git checkout 4354494d08828fe2103bfbc769b1c9424496d213
  cargo build --release --locked -p field-ffi
  (cd gnark && CGO_LDFLAGS="-L$(pwd)/../target/release" go build -o ../target/release/pico-gnark ./sdk/main)
  export PICO_GNARK_BIN="$(pwd)/target/release/pico-gnark"
  ```

  pico-lean finds a `libfield_ffi` placed next to the binary. Otherwise keep it on the loader path.
- `PICO_GNARK_IMAGE`: a trusted image built from that checkout's
  [`gnark/Dockerfile`](https://github.com/brevis-network/pico/blob/4354494d08828fe2103bfbc769b1c9424496d213/gnark/Dockerfile),
  for example with `docker build -f gnark/Dockerfile -t pico-gnark .` from the root of the Pico
  checkout cloned above (`pico-gnark-src`, at the pinned revision) and then
  `PICO_GNARK_IMAGE=pico-gnark`. pico-lean never pulls: build or `docker pull` the image yourself
  first (pin a registry image by digest). The container
  runs without networking and mounts work files plus, for proving, the key directory.

The backend handles private witness data. Use a dedicated key directory. No mode downloads keys
or runs setup implicitly.

With the second guest, pass `--checker both` to `prove` and `verify` as for COMPRESS, and pin
`pico-lean vkey --checker both`. The keys belong to the circuit, not to the guest: one key
directory serves both guests.

For a local test in `examples/quick`, use a new key directory outside `public/`.
The setup writes `pk`, `vk`, `ccs`, `manifest.json` and the Solidity verifier. Omit
`--setup` on subsequent proofs to reuse these files for the same circuit and whitelist.
On reuse, the CLI checks the manifest's `vk_root` against Pico's shipped whitelist before
proving. gnark also checks the circuit digest. A matching guest id alone is insufficient
when moving between Pico revisions.

```sh
VK=$(pico-lean vkey)
KEYS="$PWD/out-test-keys"
pico-lean prove MyProof.lean --challenge Challenge.lean --theorem Quick.eq_chain \
  --out out --groth16 --keys "$KEYS" --setup
pico-lean verify out/public --challenge Challenge.lean --theorem Quick.eq_chain \
  --vkey "$VK" --groth16 --groth16-vk "$KEYS/vk"
```

**Local setup is for tests only.** A party that controls setup can forge proofs. For a real
deployment the verifier must independently obtain the trusted Groth16 verifying key for
the agreed circuit and whitelist from a reviewed multi-party setup. This project supplies
no production keys. Keep `--vkey` (the guest program id) pinned independently as well.

Send only `public/`, containing `proof.data`, `committed.bin` and the informational
`statement.json`. The wrap files live in a temporary directory under `private/` and gnark's
proving log stays there. The verifier constructs its own gnark inputs from the pinned guest
id and committed bytes, verifies the proof, then checks those bytes against its own Lean
statement. No mode falls back to another.

The slow test uses separate prover and verifier projects. It creates disposable keys by
default or reuses the key directory passed as its first argument. To test Docker from the
repository root with the local image built above, unset `PICO_GNARK_BIN` and run

```sh
PICO_GNARK_IMAGE=pico-gnark tests/run_groth16.sh
```

The test checks valid and tampered proofs. In Docker mode it also checks that the CLI
exits with code 1 if the image is missing, even for a valid proof. Set `PL` to the path
of the `pico-lean` binary if it is outside `PATH`.

### Optional PLONK wrap

`--plonk` runs the same wrap circuit through gnark's PLONK (KZG, BN254) instead of Groth16.
The gnark backend is chosen as for the [Groth16 wrap](#optional-groth16-wrap), and the staging
and the verifier's inputs are the same; `--groth16` and `--plonk` exclude each other, on both
sides. Before it proves or verifies, pico-lean asks the backend whether it has the PLONK wrap
with its zero-knowledge option (`pico-gnark -cmd capabilities`) and stops if it does not: a
`pico-gnark` found on `PATH`, or one you set, may be older than the pinned Pico.

What differs from the Groth16 wrap is where the keys come from:

- **No setup of its own.** A Groth16 key needs a trusted setup for this one circuit, and this
  project has none. A PLONK key is computed from the circuit and a public structured reference
  string, here that of the AZTEC Ignition ceremony (2019, 176 participants). The setup samples
  nothing, so it gives everyone the same keys, and a verifier can recompute the verifying key
  instead of trusting whoever sends it.
- **Soundness rests on the ceremony** having had one honest participant, and on BN254 as with
  Groth16: about 100 bits, not post-quantum.

Both wraps are meant to hide your proof; what that rests on for PLONK is in
[Security and limitations](#security-and-limitations).

**The SRS**, once per machine:

```sh
pico-lean plonk-srs "$HOME/pico-plonk-srs"
```

It downloads the first seven files of the ceremony's sealed transcript (2.3 GB), refuses anything
but the pinned files, and writes an SRS of 2.1 GB; the downloads under `transcripts/` can be
deleted afterwards. What that establishes, and what it does not, is in
[Pico's gnark README](https://github.com/brevis-network/pico/tree/4354494d08828fe2103bfbc769b1c9424496d213/gnark#the-ignition-srs). Keep the directory writable by you alone:
pico-lean refuses one owned by another user or writable by everyone.

**Prove and verify**, in `examples/quick`:

```sh
VK=$(pico-lean vkey)
KEYS="$PWD/out-plonk-keys"
pico-lean prove MyProof.lean --challenge Challenge.lean --theorem Quick.eq_chain \
  --out out --plonk --keys "$KEYS" --setup --srs "$HOME/pico-plonk-srs"
pico-lean verify out/public --challenge Challenge.lean --theorem Quick.eq_chain \
  --vkey "$VK" --plonk --plonk-vk "$KEYS/vk"
```

`--setup` writes `pk`, `vk`, `ccs` and `manifest.json` into a new `--keys` directory; omit it
(and `--srs`) afterwards. The wrap circuit is the same for every program under one Pico
whitelist, so one key directory serves every theorem. On reuse the CLI checks, before proving,
that the manifest is a PLONK one for Pico's shipped whitelist; gnark then holds the circuit, the
key files and their SRS to the manifest.

Send only `public/`: `proof.plonk`, `committed.bin` and the informational `statement.json`.

`--plonk` wraps a proof made in one run, of either guest: with `--checker both` the commands are
the same, with that guest's `--vkey` and `--checker both` on both sides, and one key directory
serves both guests. A proof that takes several parts is wrapped as well, with either wrap: gnark
wraps the aggregator's proof, under the same keys, and `aggregate` takes `--groth16` or
`--plonk` with `--keys` as `prove` does. (`--checker both` has no leaf program: its wrap is of
one run.) The wrap circuit is the same for every program and pins the whitelist root, and the
two public inputs of a wrapped split are the aggregator's program id and the digest of the
bytes it committed, so the keys of one setup serve both kinds of proof.

`verify --groth16` and `verify --plonk` take every `--vkey` given, as `verify` does for a
COMPRESS proof: the wrapped proof is checked under each id in turn, and accepted under the one
it verifies under. Give the single-run guest's id and the aggregator's, and you need not know
whether the proof was made in one run or in several parts.

**Keys of another Pico revision.** A key directory is for one whitelist root, and the root
changes with the pinned Pico revision. With keys set up under another revision, `prove` stops
before anything is proved (`... keys target a different Pico whitelist. Use --keys for this
Pico revision`): set the keys up again with this build (`--setup` into a new `--keys`
directory, for PLONK from the same SRS directory), and give the verifier the new `vk`. A proof
wrapped under the old keys does not verify under the new `vk`, nor the other way round.

**The verifier's key.** `--plonk-vk` must come from outside the proof directory. Since the
setup is deterministic, the verifier can make it: run one `--plonk --setup` proof (of `quick`,
say) from their own SRS directory and use the `vk` it writes. For the pinned Pico's whitelist
and the Ignition SRS, the three key files have these SHA-256, which `manifest.json` records
(with `circuit_sha256` `01902e66194c3263ad536a28ea71b232c1259b9bd234691e44676ae23efea451`):

```
vk   a4b6057c0893effb143962869da3941dcf0d1c4a781d66a1fb7b3b1037728bdc
pk   517113b2b1324909937764511f81dae02dbccd2f645ae55b8a4b625071e768f7
ccs  0e70045852094f8418e347bae2fcbb84d879ef81fb46bf86d8fc1c98e650a67c
```

A key directory taken from someone else is held to these, or made again. Keep `--vkey` (the
guest program id) pinned independently as well.

**Test keys.** `pico-lean plonk-srs DIR --unsafe-test` makes an SRS whose secret is public,
without network. Keys set up from it are marked `test_only` in their manifest, anyone can forge
proofs for them, and `verify` does not take their verifying key (exit 1) unless it is given
`--plonk-test-keys`, which it then says on every run. `tests/run_plonk.sh` is the slow test on
such keys (it needs about 5 GB under `TMPDIR` and 82 GiB of RAM); pass it an existing key
directory to exercise reuse. Like the Groth16 test it runs with the Docker backend when
`PICO_GNARK_IMAGE` is set, and then also checks that a missing image is exit 1.

**Cost**, beside the Pico proof through wrap, on a 192-core EPYC 9R14 (the first two rows at 96
threads, the others at 64):

| | Groth16 | PLONK |
|---|---|---|
| gnark's prover alone | 9 s, 12 GiB | 85 s, 55 to 69 GiB |
| the whole gnark run | 1 min | 2 min 17 s |
| keys on disk | 2.3 GB | 2.8 GB |
| SRS, once | none | Ignition: about 10 min, 16 GiB. Test SRS: 1.5 min, 15 GiB |
| setup, once | 6 min, 14 GiB (with one trial proof) | 3 min, 32 GiB |
| proof | 937 bytes | 610 bytes |
| verify (gnark) | milliseconds | milliseconds |

gnark's PLONK prover runs after the Pico proof, in a process of its own, and is usually the
peak of the run: on a CPU proof of `quick` the two processes held 67 to 82 GiB together at
that point (gnark 55 to 69 GiB, the most in a run that also made the keys, and pico-lean
13 GiB), and a GPU proof needs far less of the host until then. `prove` warns when the host has
less than 82 GiB of RAM.

The circuit has 32,300,279 PLONK constraints, 96.3% of the 2^25 domain the SRS is built for.
A wrap circuit that grows by 3.9% needs a 2^26 domain, an SRS for it, and about twice the
time and memory.

### GPU proving

Build with the `cuda` feature (x86-64 Linux, NVIDIA GPU, CUDA Toolkit with `nvcc` on `PATH`; see
Pico's [requirements](https://github.com/brevis-network/pico/blob/4354494d08828fe2103bfbc769b1c9424496d213/docs/requirements.md)) and pass `--gpu`; a CUDA build proves only on the
GPU. It takes `--gpu` on the dry run as well: `prove --execute-only` without it stops and asks for
the flag. The CUDA kernels come from [pico-gpu](https://github.com/brevis-network/pico-gpu), which
Pico pins; Pico's `gpu-api` crate compiles them with `nvcc`.

```sh
cargo install --locked --path pico-lean --features cuda
```

The CUDA bindings hardcode `/usr/local/cuda`: their headers, link path and CUDA-version check all come
from there. To build against a particular toolkit, make `/usr/local/cuda` point at it and set `PATH`,
`CUDA_PATH`, `CUDA_LIB_DIR` and `CUDA_VERSION` to that same version, for example:

```sh
C=/usr/local/cuda-13.3
export PATH=$C/bin:$PATH CUDA_PATH=$C CUDA_LIB_DIR=$C/lib64 CUDA_VERSION=13.3.1
cargo install --locked --path pico-lean --features cuda
ldd $(command -v pico-lean) | grep -E 'cudart|nvrtc'
```

`/usr/local/cuda` must point at `$C` too. The last line is a check: it lists libraries of that
same version.

Changing only `PATH` gives a mixed build: kernels compiled by one `nvcc`, bindings and runtime from
another.

The build writes `libgpu_api.so` to the root of Cargo's checkout of Pico
(`$CARGO_HOME/git/checkouts/pico-*/<short rev>/`), and the binary does not record where it or the
CUDA libraries are. Point the loader at both before proving:

```sh
export LD_LIBRARY_PATH=$(dirname $(ls ${CARGO_HOME:-$HOME/.cargo}/git/checkouts/pico-*/4354494/libgpu_api.so)):$C/lib64:$LD_LIBRARY_PATH
CUDA_VISIBLE_DEVICES=0 pico-lean prove … --gpu
```

A 32 GB card fits every example above (29 GB used). Other cards are untested. The leaves of a
proof made in several parts are counted for the memory tier of the cards that prove them (see
[Proofs too large for one run](#proofs-too-large-for-one-run)).

With `--checker both` the card's use is the same, 29 GB, on `quick`, `sum-list-reverse` and
`ethlib-nonce-reuse`.

### Memory

Peak memory comes from the RISC-V phase: each chunk proved at once holds a full proving working
set, whose shape the whitelist fixes, so a CPU proof with many chunks peaks at about:

| Chunk size | `--concurrency 1` | 2 | 3 |
|---|---|---|---|
| 2^23 (default) | ~85 GiB | ~150 GiB | ~207 GiB |
| 2^22 | ~61 GiB | ~116 GiB | ~152 GiB |

(measured on a 25-chunk guest with an earlier guest build. The peak is set by the per-chunk working
set, not the cycle count, so the figures still hold; a guest with fewer chunks than the concurrency
peaks lower, e.g. `quick` is one chunk.) The table is for the default guest; the second guest
peaks about 3 GiB higher on the one-chunk `quick`. The knobs:

- `--concurrency N` (or Pico's `PROVE_CONCURRENCY`): chunk proofs in flight. The default is the
  largest N up to 4 whose peak above, plus 10 GiB, fits in detected RAM: at 2^23, 1 below
  158 GiB, 2 below 221 GiB, 3 below 284 GiB, else 4. Lower means less memory, slower proving.
- `--chunk-size-log2 22|23`: instructions per chunk. 2^22 peaks about 20 GiB lower but makes
  about 1.7x as many chunks. The program id is the same for both. The
  default is 2^23, or 2^22 on a CPU build when detected RAM is under 95 GiB (one 2^23 chunk plus
  headroom). For `prove-leaf` and `aggregate` the default is the size the split was planned at.
- `--threads N` (or `RAYON_NUM_THREADS`): prover worker threads [default: all cores]. Little
  effect on peak memory.
- `--emulation-workers N`: emulation replay workers [default: 2 below 32 GB RAM, else Pico's].

When RAM is below the peak for the chosen settings, `prove` warns that the run will swap.

`prove` prints the settings it chose before proving. `MEMORY_POOL_SIZE` and the GPU event pool
affect CUDA builds only.

These are the peaks of the Pico proof. `--plonk` adds one after it: gnark's PLONK prover needs
55 to 69 GiB of host memory, in GPU builds too, and `prove` warns when the host has less than
82 GiB (see [Optional PLONK wrap](#optional-plonk-wrap)).

For CPU proving on Linux, `cargo install --locked --path pico-lean --features jemalloc`
builds the CLI with jemalloc in place of the default system allocator. It can reduce peak
resident memory across chunks at the cost of longer proving times. The precheck still models
the guest heap. The guest ELF, program id and automatic memory estimates stay the same.

Linux: very large dependencies like Mathlib may need a higher `vm.max_map_count` than the default
65530 (importing Mathlib alone takes about 58k memory maps), e.g.
`sudo sysctl -w vm.max_map_count=1048576`. Otherwise `leanexport` fails with "failed to read file";
`pico-lean` prints this hint when that happens.

## Verifier

[VERIFYING.md](VERIFYING.md) is the verifier's guide: what `VERIFIED` means, what to install, how
to verify the shipped example proofs and a proof someone sends you, where each trusted value comes
from, how to establish the public-environment root, and what each failure and exit code means.

Other commands:

| Command | Prints |
|---|---|
| `pico-lean statement Challenge.lean --theorem Foo.my_add_comm [--public-module M]... [--checker both \| --split]` | expected PublicStatement (`--split`: of a proof made in several parts) |
| `pico-lean env-root Challenge.lean [--public-module M]...` | the public-environment root |
| `pico-lean vkey [--elf path \| --checker both \| --program agg]` | the guest program id; with `--program agg`, the id of a proof made in several parts (`--program leaf` prints the id of its leaves, which no verifier pins) |
| `pico-lean decode out/public/committed.bin` | committed bytes as JSON |
| `pico-lean plonk-srs DIR [--unsafe-test]` | gnark's progress, while it makes the SRS directory a PLONK `--setup` reads |

The prover has two more, for a proof made in several parts (see
[Proofs too large for one run](#proofs-too-large-for-one-run)):

| Command | Does |
|---|---|
| `pico-lean prove-leaf out [--leaf N]... [--execute-only]` | proves, or only counts, the stored leaves |
| `pico-lean aggregate out [--groth16 \| --plonk] [--keys DIR]` | makes the proof over the stored leaf proofs |

## Security and limitations

**Default COMPRESS mode.** Pico's STARK layers add no hiding: commitments are unsalted and
round polynomials unmasked. The COMPRESS proof does not contain the Lean proof and opens no raw
RISC-V cells, but there is no argument that nothing can be extracted from it. It reveals at least:

- **Scale.** Its public values carry the chunk count, final pc, memory high-water marks and a global
  row count: roughly how large and how hard to check the private proof is. Nothing pads this.
  For a proof made in several parts these values are the aggregator's, and the program id is
  the aggregator's too. Together they show that the proof was made in parts, and the memory
  mark gives the byte length of the aggregator's input. From it one can estimate how many
  private declarations the proof has and how often a leaf assumes one of another leaf, not how
  long they took to check.
- **Guess confirmation.** A deterministic commitment to the execution trace is public. Without a
  salt, anyone holding a candidate proof could re-run it and confirm it is the one used. Every
  `prove` mixes a fresh 32-byte salt into the guest input to prevent this (by design; not tested).
- **Proving time**, to whoever watches you prove.

**Groth16 and PLONK modes.** The intended hiding layer is the outer proof
([Groth16](#optional-groth16-wrap) or [PLONK](#optional-plonk-wrap)). Its public inputs are the
guest id and a digest of `committed.bin`: the chunk count and the other sizes COMPRESS reveals
are not among them, and the proof file has one size whatever was proved. Sharing the
intermediate STARK, witness or private logs defeats that separation. This PoC has no production
Groth16 setup and no independent privacy audit.

- *What hides.* For PLONK, gnark's blinding of every polynomial it commits to, with its
  statistical zero-knowledge option, and the operating system's random source: the distribution
  of `proof.plonk` depends on the public statement alone, up to a negligible statistical error.
  The argument is in
  [ARCHITECTURE.md](ARCHITECTURE.md#why-the-plonk-proof-reveals-nothing-of-the-witness). It does
  not rest on BN254 or on the ceremony: someone who breaks either can forge a proof, but learns
  nothing from an old `proof.plonk`. It does rest on the `pico-gnark` that ran: the one built
  from the pinned Pico always passes the option, and pico-lean refuses a backend that does not
  report it, asking before it proves and again just before it runs gnark.
- *What does not hide.* That a proof exists, and how long it took. A verifier who knows when
  you were given the Challenge sees the delay until your answer, and the files' modification
  times: they bound your proving time and with it the size of your proof. If that matters,
  reset the times (`touch -t 200001010000 out/public out/public/*`) and answer after a fixed
  delay. The statement, the guest id and the `--public-module` list are public by design.
- *Soundness.* Both proofs are over BN254: about 100 bits, and not post-quantum. A Groth16
  proof is as sound as the setup behind its key. A PLONK proof is as sound as the Ignition
  ceremony (one honest participant among 176) and gnark's PLONK, and a verifier who accepts
  test keys (`--plonk-test-keys`) accepts proofs anyone can forge.

**What a verified proof means.** "Some Lean export, every private declaration of which is accepted
by **nanoda_lib at commit 7aa17cf** (plus the changes listed in `guest/vendor/PATCHES.md`), proves a theorem
whose statement equals your Challenge's, using only whitelisted axioms, over the public environment
whose root you computed." It does **not** mean the official Lean kernel accepted it. nanoda is an
independent implementation with open soundness issues upstream (e.g. [nanoda_lib#95](https://github.com/ammkrn/nanoda_lib/issues/95),
[nanoda_lib#100](https://github.com/ammkrn/nanoda_lib/issues/100) and
[nanoda_lib#101](https://github.com/ammkrn/nanoda_lib/issues/101); the guest rejects
the inductive shapes behind these three) and about eight accept-`False` bugs fixed in Oct–Nov 2026.
Any nanoda soundness bug is a bug of this tool, and its input is adversarial: a prover can
hand-write an export.

With `--checker both`, every private declaration is accepted by **con-ron at commit 204009c** as
well as by nanoda_lib. A wrong acceptance then needs both checkers to accept the same
declaration. It is still not the official Lean kernel's verdict; see
[Two checkers](#two-checkers).

**Trusted code.** nanoda_lib@7aa17cf with the vendored patch; the guest program (`guest`)
and the `pico-lean-statement` crate (statement digest, Merkle tree, policy); with `--checker both`
also `guest/both` and con-ron-core@204009c with its driver and reader in `guest/conron`, which can
only add refusals; Pico's prover, verifier
and shipped whitelist; `pico-lean verify`; your own Lean v4.36.0 toolchain, its `leanexport`, and the
dependency revisions you build. Your project's `lakefile` and `lake-manifest.json` belong here too
(lake runs the lakefile on your machine, and the manifest picks the dependencies you trust), as does
the public-environment cache (`$PICO_LEAN_CACHE`, else `$XDG_CACHE_HOME/pico-lean` or
`~/.cache/pico-lean`, which must be writable by you alone; pico-lean refuses one owned by another
user or writable by everyone): never copy either from the prover.
`--refresh-env` rebuilds the cache entry.

**The public environment is trusted, not checked.** Its declarations are loaded without kernel
checking, and their axiom-cleanliness flags are computed from the same build output. A `.olean`
(including one downloaded with `lake exe cache get`) can contain declarations added without kernel
checking. Either trust the dependencies' builds, or replay them yourself with `leanchecker` or a
native nanoda run; `pico-lean` does not do this replay. See
[The public-environment root](VERIFYING.md#the-public-environment-root) for how to establish the
root.

**Other guest checks.** An export with any unsafe or partial declaration is rejected. Private
declarations cannot be axioms or `Quot`, and the kernel's special names (`Nat`, `Eq`, `Quot`, ...)
must come from the public environment.

Untrusted: everything the prover runs or sends besides the proof, including export metadata (the
Lean version/githash line is the prover's claim; the format the verifier expects comes from the
verifier's own export).

**Rejection means no proof.** When the guest rejects (type error, unknown axiom, wrong statement,
bad Merkle path) it panics and exits non-zero. Every proving mode fails. Only accept the selected
COMPRESS, Groth16 or PLONK proof. Pico's raw RISC-V proofs do not check the exit code.

**Other limits.**

- Lean v4.36.0 only (export format exactly 3.1.0); other toolchains are refused.
- Public theorems are used **without their proofs**: a public theorem is loaded as an axiom of
  its type. A private proof that depends on unfolding the proof of a public theorem (for example
  `decide`/`rfl` through well-founded recursion that must reduce an `Acc` proof) fails to check,
  although Lean's kernel accepts it. In a proof made in several parts (`--split`) a private
  theorem counts as an axiom of its type too, from the moment it is checked, so such a proof
  fails there even when the theorem is private; in one run it passes. If the theorem is one of
  yours, state it as a definition (`def`): a definition's value stays visible to the proofs
  after it. Lean's linter then suggests `theorem`; `set_option linter.defProp false` silences
  it. When this is why a split is refused, `prove` says so (`Why: ...`); a refusal in one run
  or in several parts names the declaration that failed in `out/private/refused-declaration.log`.
- Some honest proofs are rejected because of open nanoda bugs that make it panic on valid input:
  [nanoda_lib#102](https://github.com/ammkrn/nanoda_lib/issues/102) (projection `t.1` out of a
  single-constructor inductive family with indices),
  [nanoda_lib#87](https://github.com/ammkrn/nanoda_lib/issues/87) and
  [nanoda_lib#88](https://github.com/ammkrn/nanoda_lib/issues/88). Such a proof gets no COMPRESS proof; it is never wrongly accepted.
- With `--checker both`, a proof must also pass con-ron, which never unfolds the proof of a
  theorem, private ones included, and declines what it does not support. See
  [Two checkers](#two-checkers).
- A private inductive type is rejected if its type or constructor types contain a `let` value
  or a β-redex argument that mentions the type's own block, or if a type of the block occurs
  inside an index of a type of the block. Lean's kernel accepts some such types (in the index
  case, when reduction removes the occurrence); we found none among 3,407 inductive types of
  Lean's core, Mathlib and EthLib in the import closure of
  `EthLib.Cryptography.Proofs.Secp256k1.Curve`. It is also rejected,
  as Lean's own kernel rejects it, if a constructor's type is not written out as its parameters
  and fields followed by the type itself (a definition, or a `let` in head position, standing
  for part of it), or if a type of the block occurs in a constructor's type without the block's
  parameters.
- Prover and verifier must use the same toolchain, dependency revisions and `--public-module` list;
  otherwise the public-environment roots differ and verification fails with exit 5.
- Prover and verifier must build `pico-lean` from the same commit: a proof made with another guest
  or another Pico revision is rejected with exit 3 or 4.
- Both sides must spell `--theorem` the same way: `foo.bar` and `«foo».bar` name the same theorem,
  but verification fails with exit 5.
- Definitions the challenge declares itself (not imported) are bound by the statement digest and
  must elaborate identically on both sides. Put anything non-trivial in a module both sides import
  (as `sum-list-reverse` does with `Defs.lean`): a definition written in two files can get different
  names on the two sides (a `private` helper does), and an honest proof is then refused.
- A proof is not bound to a verifier, a prover or a time: whoever holds `public/` can show it to
  anyone.
- The guest has about 1.9 GiB of memory, and one proof has a bound on its global rows: a
  proof over either is proved in several parts (see "Proofs too large for one run"). A single
  declaration over either cannot be proved at all.
- The guest has an 8 MiB stack: a proof whose terms nest very deeply overflows it and is refused,
  with either checker.
- Heavy computation must go through public lemmas. A direct kernel evaluation of a curve
  multiplication needs over 5 GiB under the guest's allocator, and a leaf has the same
  1.9 GiB as a single run. The precheck measures this: when the check of one declaration by
  itself moves the guest's allocator through more than the whole heap, `prove` stops at once,
  in every mode, says so with the two figures, and names the declaration in
  `out/private/refused-declaration.log` (with `--split always`, in
  `out/private/split/failure.log`). No cut helps there: the proof has to change. A
  declaration that stays under the heap by itself and still does not fit a leaf of its own,
  because of what the leaf loads beside it, is found later, by that leaf's check, which ends
  the run with the same file.
- Pin the exact Pico revision. COMPRESS verification checks the whitelist shipped with the
  verifier. Groth16 and PLONK verification use the whitelist bound into the circuit behind the
  trusted `--groth16-vk` or `--plonk-vk`. The verifier must independently select the key for the
  intended circuit.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.

Third-party code keeps its own license:

- `guest/vendor/nanoda_lib`: [nanoda_lib](https://github.com/ammkrn/nanoda_lib), Apache-2.0
  (`guest/vendor/nanoda_lib/LICENSE`), modified as listed in `guest/vendor/PATCHES.md`.
- `tests/fixtures/comparator`: test projects from
  [leanprover/comparator](https://github.com/leanprover/comparator), Apache-2.0
  (`tests/fixtures/comparator/LICENSE`); see `tests/fixtures/comparator/SOURCE.md`.

The second guest and `pico-lean` itself link the `con-ron-core` crate of
[con-ron](https://github.com/leanprover/con-ron), Apache-2.0. Cargo fetches it from that
repository at commit `204009c7a601a060ccbbfb5c823013f36bf48591` (`guest/conron/Cargo.toml`);
none of its source is in this repository. The committed second ELF,
`guest/elf/pico-lean-guest-both.elf`, contains it in compiled form; the license text is
[LICENSE-APACHE](LICENSE-APACHE). con-ron has no `NOTICE` file at that commit.
