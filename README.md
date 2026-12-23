# pico-lean

`pico-lean` proves, with the [Pico](https://github.com/brevis-network/pico) zkVM, that a publicly agreed Lean 4 theorem has a
proof accepted by a Lean kernel checker ([nanoda_lib](https://github.com/ammkrn/nanoda_lib)) running
inside the Pico RISC-V guest. The prover keeps the Lean source, the proof terms and any private
helper lemmas on their own machine. The verifier receives a succinct proof and a short public
statement, and checks them against their own copy of the theorem statement.

By default, the proof ends at **COMPRESS** and `pico_verifier::verify_compress` checks it.
**COMPRESS provides no zero-knowledge guarantee.** Both parties can opt into the
[Groth16 wrap](#optional-groth16-wrap) with gnark. Read
[Security and limitations](#security-and-limitations) before relying on either mode.

> Test-only proof of concept. Do not use it where a forged or leaking proof costs anything.

For the components, data formats and trust assumptions, see [ARCHITECTURE.md](ARCHITECTURE.md).

## How it works

1. The prover and the verifier agree on `Challenge.lean` (the theorem statement with proof `sorry`)
   and the verifier picks a random 32-byte **verifier challenge** (`openssl rand -hex 32`). The
   proof commits that value, so it cannot be presented to anyone else.
2. The prover runs `pico-lean prove`. It builds the project with `lake`, exports the theorem and its
   dependency closure with Lean's built-in `leanexport`, and splits that closure. Declarations of
   the **public environment** (see below) keep only what the guest needs (types, definition
   values, inductive structure; public theorems lose their proofs): the guest recomputes each one's
   digest and checks it by Merkle proof against the public-environment root. Everything else is
   private. A native precheck runs the guest's own checking code. Then, inside the guest, nanoda
   checks every private declaration, public ones are loaded by Merkle proof without re-checking,
   the theorem's statement digest and the axiom whitelist (`propext`, `Classical.choice`,
   `Quot.sound`) are enforced, and a `PublicStatement` is committed. The prover produces a
   COMPRESS proof by default or a Groth16 proof with `--groth16`.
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

Example: the `ethlib-ecdsa` Challenge imports `EthLib.Cryptography.Proofs.Secp256k1.Curve`, and the
proof rewrites with `Point.mulNat_eq_jacobian` from that same module, so the lemma is public and no
flag is needed. Had the proof used a lemma from a module the Challenge does not import, both sides
would name that module:

```sh
pico-lean prove Ecdsa/MyProof.lean --theorem mul_owns --challenge Ecdsa/Challenge.lean \
  --public-module EthLib.Some.Other.Module --verifier-challenge 0x<hex from the verifier> --out out
pico-lean verify out/public --challenge Ecdsa/Challenge.lean --theorem mul_owns \
  --public-module EthLib.Some.Other.Module --vkey 0x… --verifier-challenge 0x<same hex>
```

## Prerequisites

| | Prover | Verifier |
|---|---|---|
| OS | Linux x86_64 or macOS on Apple silicon. GPU proving: Linux, NVIDIA GPU, CUDA Toolkit | Linux or macOS |
| Lean | [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.36.0` | same |
| Rust | [rustup](https://rustup.rs) with `nightly-2026-09-27` | same |
| Memory | Depends on the proof; see [Expected cost](#expected-cost) and [Memory](#memory) | a few GB |

Only Lean **v4.36.0** is accepted: its built-in exporter writes export format 3.1.0, the only format
the guest accepts. A project whose `lean-toolchain` pins anything else is refused.

On a fresh machine:

```sh
# Rust (skip if rustup is installed)
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain none
# Lean (skip if elan is installed)
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
# Put both on PATH in this shell (the installers add this to your shell profile for later shells)
source "$HOME/.cargo/env"; source "$HOME/.elan/env"

elan toolchain install leanprover/lean4:v4.36.0
rustup toolchain install nightly-2026-09-27
```

## Install

`pico-lean` depends on the Pico prover and verifier by git revision (`pico-lean/Cargo.toml`), the
same revision the guest is built with (`guest/Cargo.toml`). From the root of this repository:

```sh
cargo install --locked --path pico-lean
pico-lean vkey    # prints the guest program id; compare it with the one below
```

The binary embeds the prebuilt guest ELF committed at `guest/elf/pico-lean-guest.elf`.
Its program id is:

```
0x001bbc3c76a4bff77618c86101117158318226e0077838727679fb195a86abc1
```

This id is for this ELF; recheck it after rebuilding the guest (see below).

### Do I need to install Pico?

No, not to prove or verify: the Pico SDK is linked into `pico-lean`, and the guest ELF is embedded.

You need Pico's CLI and guest toolchain only to rebuild the guest ELF from source, for example to
confirm that the committed ELF and its program id match the source. The guest needs the CLI from
the pinned Pico revision and its guest toolchain `pico-4e34c34`:

```sh
# `cargo pico install` deletes every other Pico guest toolchain under ~/.pico/toolchains,
# whatever RUSTUP_HOME is. If you use other Pico versions, back that directory up first.
cargo install --locked --git https://github.com/brevis-network/pico --rev 88ae199c9d32494f54891139645dc21a36092590 pico-cli
cargo pico install

cd guest
cargo pico build                                   # writes elf/riscv64im-pico-zkvm-elf
pico-lean vkey --elf elf/riscv64im-pico-zkvm-elf   # must print the id above (Linux x86_64)
```

The guest depends on `pico-sdk` by git revision, so the ELF does not depend on where the checkout
lives. The committed ELF reproduces byte for byte on Linux x86_64; a build on macOS currently gives
a different ELF and program id, so check reproducibility on Linux. To use a rebuilt ELF, copy it over `elf/pico-lean-guest.elf` and reinstall `pico-lean`.

## Quick start

`examples/quick` proves a one-line theorem (`Quick.eq_chain : a = b → c = b → a = c`) through the
whole pipeline, including a private helper lemma. Its guest run is about 1.4M cycles (one chunk),
so proving costs only the fixed overhead of a COMPRESS proof.

```sh
cd examples/quick
VC=0x$(openssl rand -hex 32)   # the verifier's challenge; here you play both sides

# 1. Dry run: build, export, native check, guest execution. No proof. Under a minute the first
#    time (the public environment is exported and cached), a few seconds afterwards.
pico-lean prove MyProof.lean --theorem Quick.eq_chain --challenge Challenge.lean \
  --verifier-challenge $VC --out out --execute-only
#    expect "executed: 1406425 cycle(s) in 1 chunk(s)" and "matches the challenge's: true",
#    after the precheck's "estimate: guest heap 1 of 1909 MiB; about 1.5M cycles, 1 chunk(s)"

# 2. Full proof to COMPRESS (see Expected cost).
pico-lean prove MyProof.lean --theorem Quick.eq_chain --challenge Challenge.lean \
  --verifier-challenge $VC --out out

# 3. Verify, as the verifier would, from Challenge.lean and out/public only.
pico-lean verify out/public --theorem Quick.eq_chain --challenge Challenge.lean \
  --verifier-challenge $VC --vkey 0x001bbc3c76a4bff77618c86101117158318226e0077838727679fb195a86abc1
```

Run step 1 before any proof: it confirms the guest accepts your proof, and the chunk count it
prints is what drives proving time and memory.

## Examples

All under `examples/`. Each is a lake project with `Challenge.lean` and `MyProof.lean`.

| Example | Theorem (`--theorem`) | Dependencies | What it shows |
|---|---|---|---|
| `quick` | `Quick.eq_chain` | Lean core | Smallest end-to-end run: a private helper, a public theorem loaded by Merkle proof |
| `sum-list-reverse` | `Bar.sumList_reverse` | Lean core | A public definition shared through `Defs.lean`, private lemmas, `decide` |
| `ethlib-ecdsa` | `mul_owns` | EthLib, Mathlib | Knowledge of the secp256k1 secret key of a public key `Q`, recovered from two ECDSA signatures that reuse a nonce. **Test key only.** |
| `ethlib-smart-mov` | `secp256k1_resists_smart_and_mov` | EthLib, Mathlib | secp256k1 is not anomalous, and its embedding degree exceeds 100 |
| `ethlib-nonce-reuse` | `nonceReuse_gives_key_cost` | EthLib, Mathlib | One procedure of at most 7 scalar-field operations returns the private key from any two valid ECDSA signatures that share a nonce and sign different message hashes. The procedure model `Prog`, with its value and cost, is public in `Defs.lean`, so the verifier needs that file too |

The EthLib examples download Mathlib's prebuilt files: run `lake exe cache get` in the example
first (about 8 GB of disk per example). Only the ~40 EthLib modules the example imports are then
built from source, in under a minute. On Linux, raise the open-file limit first
(`ulimit -n 65536`); with the common default of 1024, `cache get` fails with "No file descriptors
available (os error 24)". Their sources live in a subdirectory, so from the root of the checkout
the commands are, for example:

```sh
cd examples/ethlib-ecdsa
VC=0x$(openssl rand -hex 32)
ulimit -n 65536
lake exe cache get
pico-lean prove Ecdsa/MyProof.lean --theorem mul_owns \
  --challenge Ecdsa/Challenge.lean --verifier-challenge $VC --out out --execute-only
```

In `ethlib-smart-mov` the group order comes from EthLib's public theorem `card_point`, which is
trusted like the rest of the public environment, and "embedding degree > 100" rules out MOV/Frey–Rück
reductions with k ≤ 100 only.

## Expected cost

Reference values measured on a shared machine; expect them to vary. `-` means not measured yet.

| Example | Guest cycles (2^23 chunks) | CPU prove: time, peak memory | Single-GPU prove: time, host / GPU memory | Verify |
|---|---|---|---|---|
| `quick` | 1.41M (1) | ~12 min, ~35 GB | 34 s, 25 GB / 29 GB | ~1 s, 0.9 GB |
| `sum-list-reverse` | 133M (16) | ~20 min, ~272 GB | 52 s, 28 GB / 29 GB | ~1 s, 0.9 GB |
| `ethlib-ecdsa` | 2.64B (323) | - | ~9.5 min, 43 GB / 29 GB | ~8 s, 2.6 GB |
| `ethlib-smart-mov` | 580M (71) | - | ~5.5 min, 37 GB / 29 GB | ~9 s, 2.7 GB |
| `ethlib-nonce-reuse` | 510M (62) | - | ~5 min, 37 GB / 29 GB | ~6 s, 2.6 GB |

Machines: CPU on a 124-core x86 server at concurrency 4 (now the default only from 284 GiB of RAM;
see [Memory](#memory)); GPU on an RTX 5090 32 GB. The prove times and memory come from an earlier
guest build with 6% (`ethlib-ecdsa`) to 42% (`quick`) more cycles, so they are upper bounds. GPU
memory stays about 29 GB whatever the chunk count; CPU memory grows with concurrency, about 85 GiB
at concurrency 1. The EthLib GPU times include about 2.5 minutes of first public-environment
export and precheck.

Verify times assume the public environment is cached. The first run for a project also builds that
cache: 17–47 s and about 1 GB for Lean core only; about 2–2.5 minutes and 5 GB more for each EthLib
example (about 310,000 public leaves: EthLib plus the Mathlib modules its Challenge imports).

On a 24 GB Apple Silicon Mac, use `--execute-only` and `verify` only. A full proof needs a Linux
host with about 72 GB of RAM or more (below 95 GiB `prove` picks 2^22 chunks, which peak at about
61 GiB at `--concurrency 1`), or a Linux host with an NVIDIA GPU; a 24 GB machine swaps heavily.
See [Memory](#memory).

## Prover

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
pico-lean prove MyProof.lean --theorem Foo.my_add_comm --challenge Challenge.lean \
  --verifier-challenge 0x<32 bytes from the verifier> --out out
```

Building the Challenge runs its code on your machine: Lean executes `#eval`, `initialize`, custom
`elab`/macros and the lakefile, which can read `MyProof.lean` or `out/private/`. Read a challenge
you did not write (and the local modules it imports) as code before building it. Never pass a
`--public-module` that is one of your private modules: its declarations would be hashed, unsalted,
into the public-environment root. Prove only with the embedded guest or an `--elf` whose
`pico-lean vkey` you checked.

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
   stops before the guest runs, and nothing is proved (`--ignore-heap-estimate` runs the guest
   anyway). Otherwise it prints the estimated guest heap, cycles and chunks, and a rough proving
   time. Only the heap limit gates proving; the cycle estimate is a guide, within about 10% on
   the examples, but large literals can be underestimated by up to about 30%. `--execute-only`
   prints no proving time, and `--skip-precheck` no estimate. The precheck is stopped after 30
   minutes (`--precheck-timeout <SECONDS>` changes the limit); `prove` then fails and nothing is
   proved.
5. Draw a fresh 32-byte salt from the OS RNG and prove in Pico whitelist mode. By default,
   stop at COMPRESS and check the result with `verify_compress`. With `--groth16`, continue
   through wrap and check the final gnark proof. Both modes check the committed statement
   against the challenge before writing public files.

`--execute-only` stops after running the guest once, without proving. It writes
`out/public/committed.bin` and `statement.json` even when the statement does not match the
challenge's (it prints `matches the challenge's: false`), and no `proof.bin`, so its `out/public/`
cannot be verified. `--no-verifier-challenge`
commits an all-zero challenge instead and prints a warning: such a proof can be replayed by anyone
who holds it.

**Default output**

```
out/public/    proof.bin  bundle.bin  committed.bin  statement.json   <- send this directory
out/private/   exports, guest input, lake/precheck/prove logs          <- never send
```

`statement.json` is informational; `verify` ignores it.

The guest's own stdout/stderr goes to `out/private/prove.log`, not the terminal. `private/` holds
your proof in clear: keep it or delete it, but never share it. The salt is not written anywhere.
Errors from building, exporting or splitting your proof, the precheck and the guest can quote
private source or declarations; they go only to the logs in `private/`. Do not forward error output
or logs to the verifier.

### Optional Groth16 wrap

Only `--groth16` runs [gnark](https://github.com/brevis-network/pico/tree/88ae199c9d32494f54891139645dc21a36092590/gnark), from the pinned Pico revision.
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
  git checkout 88ae199c9d32494f54891139645dc21a36092590
  cargo build --release --locked -p field-ffi
  (cd gnark && CGO_LDFLAGS="-L$(pwd)/../target/release" go build -o ../target/release/pico-gnark ./sdk/main)
  export PICO_GNARK_BIN="$(pwd)/target/release/pico-gnark"
  ```

  pico-lean finds a `libfield_ffi` placed next to the binary. Otherwise keep it on the loader path.
- `PICO_GNARK_IMAGE`: a trusted image built from that checkout's
  [`gnark/Dockerfile`](https://github.com/brevis-network/pico/blob/88ae199c9d32494f54891139645dc21a36092590/gnark/Dockerfile),
  for example with `docker build -f gnark/Dockerfile -t pico-gnark .` from the root of the Pico
  checkout cloned above (`pico-gnark-src`, at the pinned revision) and then
  `PICO_GNARK_IMAGE=pico-gnark`. pico-lean never pulls: build or `docker pull` the image yourself
  first (pin a registry image by digest). The container
  runs without networking and mounts work files plus, for proving, the key directory.

The backend handles private witness data. Use a dedicated key directory. No mode downloads keys
or runs setup implicitly.

For a local test in `examples/quick`, use a new key directory outside `public/`.
The setup writes `pk`, `vk`, `ccs`, `manifest.json` and the Solidity verifier. Omit
`--setup` on subsequent proofs to reuse these files for the same circuit and whitelist.
On reuse, the CLI checks the manifest's `vk_root` against Pico's shipped whitelist before
proving. gnark also checks the circuit digest. A matching guest id alone is insufficient
when moving between Pico revisions.

```sh
VC=$(openssl rand -hex 32)
VK=$(pico-lean vkey)
KEYS="$PWD/out-test-keys"
pico-lean prove MyProof.lean --challenge Challenge.lean --theorem Quick.eq_chain \
  --verifier-challenge "$VC" --out out --groth16 --keys "$KEYS" --setup
pico-lean verify out/public --challenge Challenge.lean --theorem Quick.eq_chain \
  --verifier-challenge "$VC" --vkey "$VK" --groth16 --groth16-vk "$KEYS/vk"
```

**Local setup is for tests only.** A party that controls setup can forge proofs. For a real
deployment the verifier must independently obtain the trusted Groth16 verifying key for
the agreed circuit and whitelist from a reviewed multi-party setup. This project supplies
no production keys. Keep `--vkey` (the guest program id) pinned independently as well.

Send only `public/`, containing `proof.data`, `committed.bin` and the informational
`statement.json`. The wrap files live in a temporary directory under `private/` and gnark's
proving log stays there. The verifier constructs its own gnark inputs from the pinned guest
id and committed bytes, verifies the proof, then checks those bytes against its own Lean
statement and verifier challenge. Neither mode falls back to the other.

The slow test uses separate prover and verifier projects. It creates disposable keys by
default or reuses the key directory passed as its first argument. To test Docker from the
repository root with the local image built above, unset `PICO_GNARK_BIN` and run

```sh
PICO_GNARK_IMAGE=pico-gnark tests/run_groth16.sh
```

The test checks valid and tampered proofs. In Docker mode it also checks that the CLI
exits with code 1 if the image is missing, even for a valid proof. Set `PL` to the path
of the `pico-lean` binary if it is outside `PATH`.

### GPU proving

Build with the `cuda` feature (x86-64 Linux, NVIDIA GPU, CUDA Toolkit with `nvcc` on `PATH`; see
Pico's [requirements](https://github.com/brevis-network/pico/blob/88ae199c9d32494f54891139645dc21a36092590/docs/requirements.md)) and pass `--gpu`; a CUDA build proves only on the
GPU. The CUDA kernels come from [pico-gpu](https://github.com/brevis-network/pico-gpu), which
Pico pins; Pico's `gpu-api` crate compiles them with `nvcc`.

```sh
cargo install --locked --path pico-lean --features cuda
```

The CUDA bindings hardcode `/usr/local/cuda`: their headers, link path and CUDA-version check all come
from there. To build against a particular toolkit, make `/usr/local/cuda` point at it and set `PATH`,
`CUDA_PATH`, `CUDA_LIB_DIR` and `CUDA_VERSION` to that same version, for example:

```sh
C=/usr/local/cuda-13.3   # /usr/local/cuda must point here too
export PATH=$C/bin:$PATH CUDA_PATH=$C CUDA_LIB_DIR=$C/lib64 CUDA_VERSION=13.3.1
cargo install --locked --path pico-lean --features cuda
ldd $(command -v pico-lean) | grep -E 'cudart|nvrtc'   # check: libraries of that same version
```

Changing only `PATH` gives a mixed build: kernels compiled by one `nvcc`, bindings and runtime from
another.

The build writes `libgpu_api.so` to the root of Cargo's checkout of Pico
(`$CARGO_HOME/git/checkouts/pico-*/<short rev>/`), and the binary does not record where it or the
CUDA libraries are. Point the loader at both before proving:

```sh
export LD_LIBRARY_PATH=$(dirname $(ls $CARGO_HOME/git/checkouts/pico-*/88ae199/libgpu_api.so)):$C/lib64:$LD_LIBRARY_PATH
CUDA_VISIBLE_DEVICES=0 pico-lean prove … --gpu
```

A 32 GB card fits every example above (29 GB used, `ethlib-ecdsa` included). Other cards are untested.

### Memory

Peak memory comes from the RISC-V phase: each chunk proved at once holds a full proving working
set, whose shape the whitelist fixes, so a CPU proof with many chunks peaks at about:

| Chunk size | `--concurrency 1` | 2 | 3 |
|---|---|---|---|
| 2^23 (default) | ~85 GiB | ~150 GiB | ~207 GiB |
| 2^22 | ~61 GiB | ~116 GiB | ~152 GiB |

(measured on a 25-chunk guest with an earlier guest build. The peak is set by the per-chunk working
set, not the cycle count, so the figures still hold; a guest with fewer chunks than the concurrency
peaks lower, e.g. `quick` is one chunk.) The knobs:

- `--concurrency N` (or Pico's `PROVE_CONCURRENCY`): chunk proofs in flight. The default is the
  largest N up to 4 whose peak above, plus 10 GiB, fits in detected RAM: at 2^23, 1 below
  158 GiB, 2 below 221 GiB, 3 below 284 GiB, else 4. Lower means less memory, slower proving.
- `--chunk-size-log2 22|23`: instructions per chunk. 2^22 peaks about 20 GiB lower but makes
  about 1.7x as many chunks. The program id is the same for both. The
  default is 2^23, or 2^22 on a CPU build when detected RAM is under 95 GiB (one 2^23 chunk plus
  headroom).
- `--threads N` (or `RAYON_NUM_THREADS`): prover worker threads [default: all cores]. Little
  effect on peak memory.
- `--emulation-workers N`: emulation replay workers [default: 2 below 32 GB RAM, else Pico's].

When RAM is below the peak for the chosen settings, `prove` warns that the run will swap.

`prove` prints the settings it chose before proving. `MEMORY_POOL_SIZE` and the GPU event pool
affect CUDA builds only.

For CPU proving on Linux, `cargo install --locked --path pico-lean --features jemalloc`
builds the CLI with jemalloc in place of the default system allocator. It can reduce peak
resident memory across chunks at the cost of longer proving times. The precheck still models
the guest heap. The guest ELF, program id and automatic memory estimates stay the same.

Linux: very large dependencies like Mathlib may need a higher `vm.max_map_count` than the default
65530 (importing Mathlib alone takes about 58k memory maps), e.g.
`sudo sysctl -w vm.max_map_count=1048576`. Otherwise `leanexport` fails with "failed to read file";
`pico-lean` prints this hint when that happens.

## Verifier

You need the proof's `public/` directory, your own lake project containing `Challenge.lean` (same
toolchain, the same dependency revisions in `lake-manifest.json`, and the same `--public-module`
list as agreed), and the expected program id. The project must also hold every project-local
module the Challenge imports, such as `Defs.lean` in `sum-list-reverse`. Those files are part of
the agreed challenge: read and agree to them (or write them yourself) as you do `Challenge.lean`,
and never take them unread from the prover. `MyProof.lean` is never shared.

```sh
cd ChallengeProject
pico-lean verify path/to/out/public --challenge Challenge.lean --theorem Foo.my_add_comm \
  --verifier-challenge 0x<the challenge you gave the prover> --vkey 0x<expected program id>
```

Before `VERIFIED` it prints the theorem's type as the checker sees it, pretty-printed from **your**
Challenge export, and the full committed statement.

`--vkey` is the guest program id: the 8-word `vm_vk` digest a whitelist-mode proof names, as
`pico-lean vkey` prints it. Take it from a source you trust: this README for the shipped ELF, or
`pico-lean vkey` on **your own** build of the guest from source. Never compute it from an ELF the
prover sent you; that only shows the proof matches the prover's program. `--theorem` is required:
the verifier, not the prover, names the theorem.

Cost: the STARK check itself takes well under a second. The rest is recomputing the
public-environment root locally, once per toolchain, dependency set and module list (cached
afterwards): under a minute and about 1 GB for a Challenge that imports only Lean core, about
2 minutes and 5 GB for the EthLib examples.

Exit codes:

| Exit | Meaning |
|---|---|
| 0 | `VERIFIED` |
| 1 | cannot verify: a file is missing (or is not a regular file, or is over 256 MiB), an argument value is malformed (such as `--vkey` or a challenge that is not 32 bytes of hex), the local Lean build/export failed, `--theorem` is not in your Challenge, or the Groth16 backend could not run or read its key |
| 2 | a missing or unknown command-line argument (from the argument parser) |
| 3 | the COMPRESS bundle names a different guest program |
| 4 | proof verification failed, including a Groth16 public input mismatch |
| 5 | the proof is valid but proves another statement (theorem, statement digest, public-environment root, axiom whitelist, verifier challenge, checker or format differ) |

Build prover and verifier from the same checkout (or release): the verifier pins the recursion keys'
whitelist root built into it, so a proof from a different Pico version fails verification with exit
4 even with the same program id.

Other commands:

```sh
pico-lean statement Challenge.lean --theorem Foo.my_add_comm [--verifier-challenge 0x…] [--public-module M]...  # expected PublicStatement
pico-lean env-root Challenge.lean [--public-module M]...      # the public-environment root
pico-lean vkey [--elf path]                                   # the guest program id
pico-lean decode out/public/committed.bin                     # committed bytes as JSON
```

Without `--verifier-challenge`, `statement` uses an all-zero challenge (as `--no-verifier-challenge`
does).

### The public-environment root

`verify` takes the root from your own project: your Challenge's imports, your `--public-module`
list, your toolchain and the dependency revisions in your `lake-manifest.json`. No option accepts
a root from the prover or from anywhere else. `pico-lean env-root` prints the same value:

```sh
cd ChallengeProject
pico-lean env-root --refresh-env Challenge.lean [--public-module M]...
```

The root is computed once and then read from the cache (step 3 of [Prover](#prover)), whose key
does not cover `.lake/packages`. Pass `--refresh-env`, to `env-root` and to `verify` alike,
whenever the files there may have changed since the root was stored, for example after
`lake exe cache get` or after rebuilding the dependencies from source, and whenever you compare
roots.

[`env-roots/roots.json`](env-roots/roots.json) records the roots of the shipped examples and of
Lean core alone, each with its inputs. The roots are deterministic, and
`python3 env-roots/check.py` recomputes every recorded one. A published root is something to
compare your own result with, never a substitute for computing it from your own Challenge, and
it holds for exactly the recorded imports, flags and revisions. A match shows that both sides
hold the same declarations, not that anything checked them. When you set a challenge, publish
your `env-root` and `statement` output next to it, so that both sides see they agree before
anyone proves. [ARCHITECTURE.md](ARCHITECTURE.md#the-public-environment-root) says what a root
depends on, what recomputing it establishes for a source build and for Mathlib's cache, and why
it is deterministic.

## Security and limitations

**Default COMPRESS mode.** Pico's STARK layers add no hiding: commitments are unsalted and
round polynomials unmasked. The COMPRESS proof does not contain the Lean proof and opens no raw
RISC-V cells, but there is no argument that nothing can be extracted from it. It reveals at least:

- **Scale.** Its public values carry the chunk count, final pc, memory high-water marks and a global
  row count: roughly how large and how hard to check the private proof is. Nothing pads this.
- **Guess confirmation.** A deterministic commitment to the execution trace is public. Without a
  salt, anyone holding a candidate proof could re-run it and confirm it is the one used. Every
  `prove` mixes a fresh 32-byte salt into the guest input to prevent this (by design; not tested).
- **Proving time**, to whoever watches you prove.

**Groth16 mode.** The intended hiding layer is the [outer proof](#optional-groth16-wrap).
Sharing the intermediate STARK, witness or private logs defeats that separation. The statement,
guest id and any observed proving time remain visible. This PoC has no production setup or
independent privacy audit.

**What a verified proof means.** "Some Lean export, every private declaration of which is accepted
by **nanoda_lib at commit 7aa17cf** (plus the patch in `guest/vendor/PATCHES.md`), proves a theorem
whose statement equals your Challenge's, using only whitelisted axioms, over the public environment
whose root you computed." It does **not** mean the official Lean kernel accepted it. nanoda is an
independent implementation with open soundness issues upstream (e.g. [nanoda_lib#95](https://github.com/ammkrn/nanoda_lib/issues/95),
[nanoda_lib#100](https://github.com/ammkrn/nanoda_lib/issues/100) and
[nanoda_lib#101](https://github.com/ammkrn/nanoda_lib/issues/101); the guest rejects
the inductive shapes behind these three) and about eight accept-`False` bugs fixed in Oct–Nov 2026.
Any nanoda soundness bug is a bug of this tool, and its input is adversarial: a prover can
hand-write an export.

**Trusted code.** nanoda_lib@7aa17cf with the vendored patch; the guest program (`guest`)
and the `pico-lean-statement` crate (statement digest, Merkle tree, policy); Pico's prover, verifier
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
[The public-environment root](#the-public-environment-root) for how to establish the root.

**Other guest checks.** An export with any unsafe or partial declaration is rejected. Private
declarations cannot be axioms or `Quot`, and the kernel's special names (`Nat`, `Eq`, `Quot`, ...)
must come from the public environment.

Untrusted: everything the prover runs or sends besides the proof, including export metadata (the
Lean version/githash line is the prover's claim; the format the verifier expects comes from the
verifier's own export).

**Rejection means no proof.** When the guest rejects (type error, unknown axiom, wrong statement,
bad Merkle path) it panics and exits non-zero. Both proving modes fail. Only accept the selected
COMPRESS or Groth16 proof. Pico's raw RISC-V proofs do not check the exit code.

**Other limits.**

- Lean v4.36.0 only (export format exactly 3.1.0); other toolchains are refused.
- Public theorems are loaded **without their proofs**. A private proof that depends on unfolding a
  public theorem (for example `decide`/`rfl` through well-founded recursion that must reduce an
  `Acc` proof) fails to check.
- Some honest proofs are rejected because of open nanoda bugs that make it panic on valid input:
  [nanoda_lib#102](https://github.com/ammkrn/nanoda_lib/issues/102) (projection `t.1` out of a
  single-constructor inductive family with indices),
  [nanoda_lib#87](https://github.com/ammkrn/nanoda_lib/issues/87) and
  [nanoda_lib#88](https://github.com/ammkrn/nanoda_lib/issues/88). Such a proof gets no COMPRESS proof; it is never wrongly accepted.
- A private inductive type is rejected if its type or constructor types contain a `let` value
  or a β-redex argument that mentions the type's own block, or if a type of the block occurs
  inside an index of a type of the block. Lean's kernel accepts some such types (in the index
  case, when reduction removes the occurrence); we found none among 3,407 inductive types of
  Lean's core, Mathlib and EthLib that the `ethlib-ecdsa` example imports. It is also rejected,
  as Lean's own kernel rejects it, if a constructor's type is not written out as its parameters
  and fields followed by the type itself (a definition, or a `let` in head position, standing
  for part of it), or if a type of the block occurs in a constructor's type without the block's
  parameters.
- Prover and verifier must use the same toolchain, dependency revisions and `--public-module` list;
  otherwise the public-environment roots differ and verification fails with exit 5.
- Both sides must spell `--theorem` the same way: `foo.bar` and `«foo».bar` name the same theorem,
  but verification fails with exit 5.
- A private `partial def` or `unsafe def` anywhere in the proof's closure makes the export rejected,
  even for an honest proof.
- Definitions the challenge declares itself (not imported) are bound by the statement digest and
  must elaborate identically on both sides. Put anything non-trivial in a module both sides import
  (as `sum-list-reverse` does with `Defs.lean`): a recursive definition written in two files gets different
  auxiliary names, and an honest proof is rejected.
- A proof is bound to one verifier challenge, not to a prover identity: whoever holds `public/` can
  show it to the verifier who chose that challenge, and a proof made with `--no-verifier-challenge`
  can be shown to anyone.
- The guest has about 1.9 GiB of memory: very large proof closures cannot be checked.
- Heavy computation must go through public lemmas. A direct kernel evaluation of a curve
  multiplication needs over 5 GiB under the guest's allocator; the precheck now rejects it in
  seconds (in the guest it ran out of heap after about 30 minutes).
- Pin the exact Pico revision. COMPRESS verification checks the whitelist shipped with the
  verifier. Groth16 verification uses the whitelist bound into the circuit behind the trusted
  `--groth16-vk`. The verifier must independently select the key for the intended circuit.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.

Third-party code keeps its own license:

- `guest/vendor/nanoda_lib`: [nanoda_lib](https://github.com/ammkrn/nanoda_lib), Apache-2.0
  (`guest/vendor/nanoda_lib/LICENSE`), modified as listed in `guest/vendor/PATCHES.md`.
- `tests/fixtures/comparator`: test projects from
  [leanprover/comparator](https://github.com/leanprover/comparator), Apache-2.0
  (`tests/fixtures/comparator/LICENSE`); see `tests/fixtures/comparator/SOURCE.md`.
