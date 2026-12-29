# GPU proving and memory

## GPU proving

Build with the `cuda` feature (x86-64 Linux, NVIDIA GPU, CUDA Toolkit with `nvcc` on `PATH`; see
Pico's [requirements](https://github.com/brevis-network/pico/blob/c474143606632010862870375b699f4cd9fb3bb6/docs/requirements.md)) and pass `--gpu`; a CUDA build proves only on the
GPU. It takes `--gpu` on the dry run as well: `prove --execute-only` without it stops and asks for
the flag. The CUDA kernels come from [pico-gpu](https://github.com/brevis-network/pico-gpu), which
Pico pins; Pico's `gpu-api` crate compiles them with `nvcc`.

The build also needs `protoc` 3.15 or later on `PATH`, and `libclang` (`libclang-dev` on Ubuntu).
The distribution's `protoc` may be too old, as Ubuntu 22.04's 3.12.4 is: take an
[official release](https://github.com/protocolbuffers/protobuf/releases) then, and keep its
`include` directory beside its `bin`.

```sh
cargo install --locked --path pico-lean --features cuda
```

This replaces an installed CPU build, which has the same name and place: to keep both, add
`--root <DIR>`, which installs this one as `<DIR>/bin/pico-lean`. The first run of the new binary
exports the public environment again ([Prover](prover-reference.md#prover)).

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
CUDA libraries are. Point the loader at both before running any command of this build (`$C` is
the toolkit above, or `/usr/local/cuda`):

```sh
export LD_LIBRARY_PATH=$(dirname $(ls ${CARGO_HOME:-$HOME/.cargo}/git/checkouts/pico-*/c474143/libgpu_api.so)):${C:-/usr/local/cuda}/lib64:$LD_LIBRARY_PATH
CUDA_VISIBLE_DEVICES=0 pico-lean prove … --gpu
```

`CUDA_VISIBLE_DEVICES` chooses which card(s) to prove on (`0` for a single card, `0,1,2,3` for four
cards, or unset to use all visible cards). For a proof made in several parts, up to four visible
cards prove each leaf together in a single process; with more than four visible cards (such as an
8-GPU host), `prove` and `prove-leaf` split them into balanced groups of up to four cards (two 4-GPU
workers on 8 GPUs) and prove multiple leaves in parallel while writing each leaf's `root.v3` to disk
as it finishes; a leaf that `prove` proves while it still counts others is on disk to stay once the
plan is stored ([Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run)). The
aggregator is proved on one card, the first visible one, and a wrap of its proof with it: a further
card makes the program's keys once more, which takes longer than it saves. `prove` does this in a
process of its own, which gives the card back before gnark runs. The leaf proofs stay in
`out/private/split`. If the finished aggregator's proof cannot be written to the disk, `prove`
fails; once there is room, `pico-lean aggregate out --gpu` makes it again.

A run takes most of the memory of every card it proves on, so none of them can be held by another
process, not even in part. Name the free ones in `CUDA_VISIBLE_DEVICES`:

| What is proved | Cards it takes |
|---|---|
| a proof in one run, with a wrap or without | every visible one |
| the leaves of a proof in several parts | every visible one |
| the aggregator, with a wrap or without | the first visible one |

A 32 GB card fits every [example in the README](../README.md#examples) (29 GB used). Other
cards are untested. The leaves of a proof made in several parts are counted for the memory tier of
the cards that prove them (see
[Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run)).

With `--checker both` the card's use is the same, 29 GB, on `quick`, `sum-list-reverse` and
`ethlib-nonce-reuse`.

## Memory

On a CPU, peak memory comes from the RISC-V phase: each chunk proved at once holds a full proving
working set, whose shape the whitelist fixes, so a proof with many chunks peaks at about:

| Chunk size | `--concurrency 1` | 2 | 3 |
|---|---|---|---|
| 2^23 (default) | ~85 GiB | ~150 GiB | ~207 GiB |
| 2^22 | ~61 GiB | ~116 GiB | ~152 GiB |

(measured on a 25-chunk guest. The peak is set by the per-chunk working set, not by the cycle
count; a guest with fewer chunks than the concurrency peaks lower, e.g. `quick` is one chunk.) The table is for the default guest; the second guest peaks about 3 GiB
higher on the one-chunk `quick`. The knobs:

- `--concurrency N` (or Pico's `PROVE_CONCURRENCY`): chunk proofs in flight on a CPU. The default
  is the largest N up to 4 whose modelled peak (85 GiB, plus 63 GiB per further chunk, at 2^23; 62
  plus 55 at 2^22), plus 10 GiB, fits in detected RAM: at 2^23, 1 below 158 GiB, 2 below 221 GiB,
  3 below 284 GiB, else 4. Lower means less memory, slower proving. It does nothing with `--gpu`:
  Pico's GPU pipeline schedules the proofs on the cards itself.
- `--chunk-size-log2 22|23`: instructions per chunk. 2^22 peaks about 24 GiB lower at
  `--concurrency 1`, more at higher concurrency, but makes about 1.7x as many chunks. The
  program id is the same for both. The
  default is 2^23, or 2^22 on a CPU build when detected RAM is under 95 GiB (one 2^23 chunk plus
  headroom). For `prove-leaf` and `aggregate` the default is the size the split was planned at.
- `--threads N` (or `RAYON_NUM_THREADS`): prover worker threads [default: all cores]. Little
  effect on peak memory. Each worker has a stack of 16 MiB, which `pico-lean` sets itself:
  `RUST_MIN_STACK` raises it when it names more bytes than that, and never lowers it. The
  variable still sets the stack of the other threads of the process, those Pico starts itself
  among them.
- `--emulation-workers N`: emulation replay workers [default: 2 below 32 GB RAM, else Pico's].

When RAM is below the peak for the chosen settings, `prove` warns that the run will swap.

`prove` prints the settings it chose before proving. `MEMORY_POOL_SIZE` and the GPU event pool
affect CUDA builds only.

With `--gpu` the host's memory follows Pico's host-memory tier. `PICO_HOST_MEM=low` or `high` sets
the tier. Without it, a host, or a container, with 500 GB of memory or more is in the high tier.
While `prove` counts leaves beside the workers that prove them, it sets aside for each worker 80 GiB
in the high tier and 48 GiB in the low one. A worker on four cards has peaked between 72 and
76 GiB over 15 leaves in the high tier, and at 41.5 GiB over 30 in the low one.

These are the peaks of the Pico proof. `--plonk` adds one after it: gnark's PLONK prover needs
55 to 69 GiB of host memory, in GPU builds too, and `prove` warns when the host has less than
82 GiB (see [Optional PLONK wrap](wraps.md#optional-plonk-wrap)).

For CPU proving on Linux, `cargo install --locked --path pico-lean --features jemalloc`
builds the CLI with jemalloc in place of the default system allocator. It can reduce peak
resident memory across chunks at the cost of longer proving times. The precheck still models
the guest heap. The guest ELF, program id and automatic memory estimates stay the same.

Linux: very large dependencies like Mathlib may need a higher `vm.max_map_count` than the default
65530 (importing Mathlib alone takes about 58k memory maps), e.g.
`sudo sysctl -w vm.max_map_count=1048576`. Otherwise `leanexport` fails with "failed to read file";
`pico-lean` prints this hint when that happens.
