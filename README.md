# pico-lean

`pico-lean` proves, with the [Pico](https://github.com/brevis-network/pico) zkVM, that a publicly agreed Lean 4 theorem has a
proof accepted by a Lean kernel checker ([nanoda_lib](https://github.com/ammkrn/nanoda_lib)) running
inside the Pico RISC-V guest. The prover keeps the Lean source, the proof terms and any private
helper lemmas on their own machine. The verifier receives a succinct proof and a short public
statement, and checks them against their own copy of the theorem statement.

**Start here.**

- To prove a theorem of your own, a large one included: [PROVING.md](PROVING.md), a guide in
  seven steps.
- To verify a proof, starting with the example proofs shipped in this repository:
  [VERIFYING.md](VERIFYING.md).
- For the components, data formats and trust assumptions: [ARCHITECTURE.md](ARCHITECTURE.md).

**Two kernel checkers.** `pico-lean` checks a proof made in one run with one of two guest programs,
built on two Lean kernel checkers written independently of each other. The default guest checks a
proof with nanoda_lib. The second
guest, which `--checker both` selects, first checks every private declaration with
[con-ron](https://github.com/leanprover/con-ron) and then runs the whole check of the default
guest, so a proof passes only if both checkers accept it. See [Two checkers](docs/two-checkers.md#two-checkers).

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
[Groth16 wrap](docs/wraps.md#optional-groth16-wrap) or the [PLONK wrap](docs/wraps.md#optional-plonk-wrap) with gnark. Read
[Security and limitations](docs/security-and-limitations.md#security-and-limitations) before relying on any mode.

> Test-only proof of concept. Do not use it where a forged or leaking proof costs anything.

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
strictest check, build the dependencies locally from source: `--from-source <package>` does
that for one package. Agree on it with the prover: Mathlib compiled from its sources can give
another root than its downloaded files. `pico-lean` does not let Lake fetch prebuilt builds of
packages by itself: a package that is not built yet is compiled from its sources, and what you
fetched or built beforehand is used as it is (`LAKE_NO_CACHE=false` turns this off). Both sides
read only the compiled files Lake itself uses for the pinned sources, and refuse a dependency
whose repository carries compiled files or whose checkout has been changed
([What the statement is computed from](VERIFYING.md#what-the-statement-is-computed-from)).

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
| Memory | Depends on the proof; see [Expected cost](#expected-cost) and [Memory](docs/gpu-and-memory.md#memory) | a few GB |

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

`pico-lean` depends on the Pico prover and verifier by git revision (`pico-lean/Cargo.toml`).
The guests are built from the revision `guest/Cargo.toml` names; the guest SDK is identical in the
two. From the root of this repository:

```sh
cargo install --locked --path pico-lean
pico-lean vkey
```

`pico-lean vkey` prints the guest program id; compare it with the one below.
The binary embeds the prebuilt guest ELF committed at `guest/elf/pico-lean-guest.elf`.
Its program id is:

```
0x24fc336e33654cbf17c518ac6618b9d215d26b3522bd1dd56ffc425061affc04
```

This id is for this ELF; recheck it after rebuilding the guest
([Do I need to install Pico?](docs/rebuilding-the-guests.md)).

It also embeds the second guest, `guest/elf/pico-lean-guest-both.elf`, which `--checker both`
selects (see [Two checkers](docs/two-checkers.md#two-checkers)). `pico-lean vkey --checker both` prints its program id:

```
0x0cf9292b15acc71b66c7c81e6afc9d1521de5534358c69cd709a86e676960c02
```

A proof made in several parts is verified under the aggregator's id, which
`pico-lean vkey --program agg` prints (`--program leaf` prints the leaf's, which the aggregator
claims and no verifier pins):

```
0x6d557dab4f0b5f9b3fdb447f2d64ac5a30170f8e61a57c0c5a12eca926c08750
```

### Do I need to install Pico?

No, not to prove or verify: the Pico SDK is linked into `pico-lean`, and the guest ELFs are
embedded. You need Pico's CLI and guest toolchain only to rebuild the guest ELFs from source, for
example to confirm that the committed ELFs and their program ids match the source.

See [Do I need to install Pico?](docs/rebuilding-the-guests.md).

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

   Expect "executed: 843893 cycle(s) in 1 chunk(s)" and "matches the challenge's: true",
   after the precheck estimate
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
[Proofs too large for one run](docs/large-proofs.md#proofs-too-large-for-one-run)).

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

The first command is the dry run. Expect "executed: 2997329 cycle(s) in 1 chunk(s)" and
"matches the challenge's: true", after the precheck estimate.

## Examples

All under `examples/`. Each is a lake project with `Challenge.lean` and `MyProof.lean`.

| Example | Theorem (`--theorem`) | Dependencies | What it shows |
|---|---|---|---|
| `quick` | `Quick.eq_chain` | Lean core | Smallest end-to-end run: a private helper, a public theorem loaded by Merkle proof |
| `sum-list-reverse` | `Bar.sumList_reverse` | Lean core | A public definition shared through `Defs.lean`, private lemmas, `decide` |
| `ethlib-nonce-reuse` | `nonceReuse_gives_key_cost` | EthLib, Mathlib | One procedure of at most 7 scalar-field operations returns the private key from any two valid ECDSA signatures that share a nonce and sign different message hashes. The procedure model `Prog`, with its value and cost, is public in `Defs.lean`, so the verifier needs that file too |
| `elliptic-logarithm-search` | `elliptic_logarithm_search` | an 880-module development, Mathlib | The privacy axis at scale: one agreed statement from a public module, proved by the development's 879 other modules (13,951 private declarations), which take no part in the verification. Proved in several leaves on 8 GPUs; no proof ships |
| `ecdlp-sqrt12-search` | `ecdlp_sqrt12_search` | a 547-module development, Mathlib | The privacy axis at scale: one agreed statement, proved by a development of which 50 modules reach the verifier and 497, with the 19,847 private declarations the proof uses, stay with the prover. Proved in 99 leaves on 4 GPUs; no proof ships |

`quick` and `sum-list-reverse` ship a proof of their theorem in `proof/public/`, which
[VERIFYING.md](VERIFYING.md) verifies without proving anything. Only the examples that depend on
Lean core alone ship a proof: every change of the guest program makes them again, and those two are
cheap to remake. An example with external dependencies, such as `ethlib-nonce-reuse`, comes as
source only, with a README that says how to prove and verify it. `ecdlp-sqrt12-search` ships
none; its README says how it is run.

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
| `quick` | 0.84M (1) | 2 min 53 s, 20 GiB (192-core server); an earlier guest: ~12 min, ~35 GB | 34 s, 25 GB / 29 GB | ~1 s, 0.9 GB |
| `sum-list-reverse` | 81.6M (10) | ~20 min, ~272 GB | 52 s, 28 GB / 29 GB | ~1 s, 0.9 GB |
| `ethlib-nonce-reuse` | 279M (34) | - | ~5 min, 37 GB / 29 GB | ~6 s, 2.6 GB |
| `elliptic-logarithm-search` | 208.5G (24,938), in 20 leaves (its README) | - | 8 GPUs: ~3 h 44 min end to end, 75 GiB host (its README) | 16 s, 2.9 GB |
| `ecdlp-sqrt12-search` | 904.9G (108,031), in 99 leaves (its README) | - | 4 GPUs: leaves 5 h 26 min in 13 batches and 61.4 GiB host; counts 8 h 28 min on a busy CPU host (its README) | 6 min 35 s with the first export of the public environment, 15.0 GiB |

Machines: CPU on a 124-core x86 server, except where a 192-core one is named, at concurrency 4
(the default only from 284 GiB of RAM; see [Memory](docs/gpu-and-memory.md#memory)); GPU on an RTX
5090 32 GB. Except for the `elliptic-logarithm-search` and `ecdlp-sqrt12-search` rows, the prove
times and memory come from an earlier guest build that ran more cycles on these examples, so they
are upper bounds. GPU memory stays about 29 GB whatever the chunk count; CPU memory grows with
concurrency, about 85 GiB at concurrency 1. The `ethlib-nonce-reuse` GPU time includes about 2.5
minutes of first public-environment export and precheck. `elliptic-logarithm-search` is proved
in several parts on one host with 8 GPUs of the same tier, and its time is end to end, from the
export to the aggregator's proof, the leaves' counts in the emulator included (its README has
the stages). `ecdlp-sqrt12-search` was counted on a CPU host and proved on another with 4 GPUs
of the same tier, in batches between other users' turns, so its figures are by stage, not end
to end (its README has them); the other examples ran on one card. The aggregator over 30 leaf proofs
of another development took 44 s on one card and 27 GiB of host memory.

With `--checker both` the guest runs longer, because con-ron checks every private declaration
before nanoda does:

| Example | Default guest: cycles (2^23 chunks) | `--checker both`: cycles (2^23 chunks) |
|---|---|---|
| `quick` | 0.84M (1) | 3.00M (1) |
| `sum-list-reverse` | 81.6M (10) | 147M (18) |
| `ethlib-nonce-reuse` | 279M (34) | 439M (54) |

Proving time follows the chunk count. A CPU proof of `quick` with `--checker both` took 3 min 12 s
and peaks at 23 GiB, against 2 min 53 s and 20 GiB with the default guest (192-core server,
concurrency 4).

Verify times assume the public environment is cached. The first run for a project also builds that
cache: under a minute and about 1 GB for Lean core only; a few minutes and about 5 GB for
`ethlib-nonce-reuse` (about 305,000 public leaves: EthLib plus the Mathlib modules its Challenge
imports). [VERIFYING.md](VERIFYING.md) has the verifier's costs.

On a 24 GB Apple Silicon Mac, use `--execute-only` and `verify` only. A full proof needs a host
with about 72 GB of RAM or more (below 95 GiB `prove` picks 2^22 chunks, which peak at about
61 GiB at `--concurrency 1`), or a Linux host with an NVIDIA GPU; a 24 GB machine swaps heavily.
See [Memory](docs/gpu-and-memory.md#memory).

## Two checkers

`pico-lean` ships four guest programs. Two check a proof in one run, and `--checker` selects one of
them, on `prove`, `verify`, `statement` and `vkey`. The other two are the leaf and the aggregator of
a proof made in several parts ([Proofs too large for one run](docs/large-proofs.md#proofs-too-large-for-one-run)), which
`vkey --program` names; the verifier of such a proof pins the aggregator's id:

| `--checker` | A private declaration must be accepted by | Program id | `checker_id` in the statement |
|---|---|---|---|
| `nanoda` (default) | nanoda | `0x24fc336e33654cbf17c518ac6618b9d215d26b3522bd1dd56ffc425061affc04` | `0xbc2af41fc7aa52a5f4e5c74987488a5772b30b22c4982f28a8cda5b192696433` |
| `both` | con-ron and nanoda | `0x0cf9292b15acc71b66c7c81e6afc9d1521de5534358c69cd709a86e676960c02` | `0x6137624f59f6fcaa90abd330f5cbcb85298a07770274b1e80eade850304398ca` |
| `--split` (`vkey --program leaf`) | nanoda, with a checked private theorem sealed from then on | `0x708733ed2e9320d51d6ed4e8116cf22a085ac1c369af16d0608497b244cee2ef` | none: a leaf commits the record of its check |
| `--split` (`vkey --program agg`) | each leaf it claims, with the id above | `0x6d557dab4f0b5f9b3fdb447f2d64ac5a30170f8e61a57c0c5a12eca926c08750` | `0xbfabb8fa6dde2d1319c9663ef98f60cde986cd6b5f645a13cda2a63768342c3e` |

Prover and verifier choose the same checker, and the verifier pins that guest's id.

See [Two checkers](docs/two-checkers.md).

## Prover

Building the Challenge runs its code on your machine: Lean executes `#eval`, `initialize`, custom
`elab`/macros and the lakefile, which can read `MyProof.lean` or `out/private/`. Read a challenge
you did not write (and the local modules it imports) as code before building it. Never pass a
`--public-module` that is one of your private modules: its declarations would be hashed, unsalted,
into the public-environment root. `private/` holds your proof in clear: keep it or delete it, but
never share it. A later run on the same `--out` does not delete a finished proof that `public/`
holds: it moves it to a directory of its own under `private/earlier/`, where it stays until you
remove it. Copy out of there what you still want before you delete `private/`.

See [Prover](docs/prover-reference.md).

### Proofs too large for one run

One run of the guest is limited: about 1.9 GiB of heap, and Pico's bound on the rows that tie the
chunks of one proof together (the global rows), which this guest reaches somewhere between 6 and 20
G cycles, depending on what the proof does. Without `--split`, and with `--split auto`, `prove`
chooses between one run and several parts. The result is one proof, verified in one step: this is
the way to prove a large proof. **The program id of such a proof is the aggregator's**
(`pico-lean vkey --program agg`), not the single-run guest's: `prove` prints it, and the verifier
passes that id to `verify --vkey`.

See [Proofs too large for one run](docs/large-proofs.md).

### Optional Groth16 wrap

Only `--groth16`, `--plonk` and `plonk-srs` run
[gnark](https://github.com/brevis-network/pico/tree/c474143606632010862870375b699f4cd9fb3bb6/gnark),
from the pinned Pico revision. By default `--groth16` needs only Go 1.24 or later, a C compiler and
the Rust toolchain (rustup). **Local setup is for tests only.** A party that controls setup can
forge proofs.

See [Optional Groth16 wrap](docs/wraps.md#optional-groth16-wrap).

### Optional PLONK wrap

`--plonk` runs the same wrap circuit through gnark's PLONK (KZG, BN254) instead of Groth16. A PLONK
key is computed from the circuit and a public structured reference string, here that of the AZTEC
Ignition ceremony (2019, 176 participants). **Soundness rests on the ceremony** having had one
honest participant, and on BN254 as with Groth16: about 100 bits, not post-quantum. `--plonk-vk`
must come from outside the proof directory.

See [Optional PLONK wrap](docs/wraps.md#optional-plonk-wrap).

### GPU proving

Build with the `cuda` feature (x86-64 Linux, NVIDIA GPU, CUDA Toolkit with `nvcc` on `PATH`,
`protoc` 3.15 or later, `libclang`; see Pico's
[requirements](https://github.com/brevis-network/pico/blob/c474143606632010862870375b699f4cd9fb3bb6/docs/requirements.md))
and pass `--gpu`; a CUDA build proves only on the GPU. It takes `--gpu` on the dry run as well:
`prove --execute-only` without it stops and asks for the flag. A 32 GB card fits every example above
(29 GB used). Other cards are untested. A run needs the memory of every card it proves on: where
other processes use some, name the free ones in `CUDA_VISIBLE_DEVICES`.

See [GPU proving](docs/gpu-and-memory.md#gpu-proving).

### Memory

`--concurrency N` (or Pico's `PROVE_CONCURRENCY`): chunk proofs in flight on a CPU. Lower means less
memory, slower proving; with `--gpu` it does nothing. When RAM is below the peak for the chosen
settings, `prove` warns that the run will swap. Linux: very large dependencies like Mathlib may need
a higher `vm.max_map_count` than the default 65530 (importing Mathlib alone takes about 58k memory
maps), e.g. `sudo sysctl -w vm.max_map_count=1048576`.

See [Memory](docs/gpu-and-memory.md#memory).

## Verifier

[VERIFYING.md](VERIFYING.md) is the verifier's guide: what `VERIFIED` means, what to install, how
to verify the shipped example proofs and a proof someone sends you, where each trusted value comes
from, how to establish the public-environment root, and what each failure and exit code means.

Other commands:

| Command | Prints |
|---|---|
| `pico-lean statement Challenge.lean --theorem Foo.my_add_comm [--public-module M]... [--from-source P]... [--checker both \| --split]` | expected PublicStatement (`--split`: of a proof made in several parts) |
| `pico-lean env-root Challenge.lean [--public-module M]... [--from-source P]...` | the public-environment root |
| `pico-lean vkey [--elf path \| --checker both \| --program agg]` | the guest program id; with `--program agg`, the id of a proof made in several parts (`--program leaf` prints the id of its leaves, which no verifier pins) |
| `pico-lean decode out/public/committed.bin` | committed bytes as JSON |
| `pico-lean plonk-srs DIR [--unsafe-test]` | gnark's progress, while it makes the SRS directory a PLONK `--setup` reads |

The prover has three more: two for a proof made in several parts (see
[Proofs too large for one run](docs/large-proofs.md#proofs-too-large-for-one-run)), and one
for a proof that `prove` refused (see [When `prove` stops](PROVING.md#6-when-prove-stops)):

| Command | Does |
|---|---|
| `pico-lean prove-leaf out [--leaf N]... [--execute-only]` | proves, or only counts, the stored leaves |
| `pico-lean aggregate out [--groth16 \| --plonk] [--keys DIR]` | makes the proof over the stored leaf proofs |
| `pico-lean prompt out` | prints the prompt for a coding agent that the last refused `prove` wrote to `out/private/agent-prompt.txt`; private, like that directory |

## Security and limitations

**Default COMPRESS mode.** Pico's STARK layers add no hiding: commitments are unsalted and round
polynomials unmasked. The COMPRESS proof does not contain the Lean proof and opens no raw RISC-V
cells, but there is no argument that nothing can be extracted from it.

**What a verified proof means.** "Some Lean export, every private declaration of which is accepted
by **nanoda_lib at commit 7aa17cf** (plus the changes listed in `guest/vendor/PATCHES.md`), proves a
theorem whose statement equals your Challenge's, using only whitelisted axioms, over the public
environment whose root you computed." It does **not** mean the official Lean kernel accepted it.

This PoC has no production Groth16 setup and no independent privacy audit.

See [Security and limitations](docs/security-and-limitations.md).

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
