# `ethlib-nonce-reuse`

A usage example with real dependencies: the theorem is about secp256k1 as
[EthLib](https://github.com/ethereum/EthLib) defines it, so the public environment is Lean core,
Mathlib and EthLib rather than Lean core alone.

`nonceReuse_gives_key_cost` states that one procedure of at most 7 operations in the scalar field
`Fn` returns the private key from the values of any two ECDSA signatures on secp256k1, made as
SEC 1 specifies, that share a nonce and sign different hashes. The procedure model `Prog`, with
its value and its cost, is in `NonceReuseCost/Defs.lean`, which the Challenge imports: the
verifier needs that file too, and every definition in it is part of the statement.

## Dependencies

`lakefile.lean` pins EthLib at commit `1f08cb2`, and `lake-manifest.json` pins Mathlib `v4.36.0`
and the twelve other packages EthLib brings. `lake exe cache get` clones them and downloads
Mathlib's prebuilt files, about 9 GB of disk and a few minutes over the network; only the ~40
EthLib modules the example imports are then built from source, in under a minute. On Linux, raise
the open-file limit first (`ulimit -n 65536`): with the common default of 1024, `cache get` fails
with "No file descriptors available (os error 24)".

## What is public

The public environment is the import closure of `NonceReuseCost/Challenge.lean`:
`EthLib.Cryptography.Proofs.Secp256k1.Inverse`, `Mathlib.Tactic.Ring` and the local
`NonceReuseCost.Defs`, about 305,000 leaves in all (`env-roots/roots.json` records its root).
Everything in it is trusted as the verifier's own Lean build checked it. The proof rewrites
with `Fn.toZMod_inv` from a module the Challenge already imports, so no `--public-module` flag is
needed; had it used a lemma from a module outside that closure, prover and verifier would both
name the module with `--public-module`, as the main README's
[How it works](../../README.md#how-it-works) says. The one private helper, `recover_eq`, is the
field algebra of the recovery; it is checked inside the guest.

## Running it

No proof ships with this example: proofs ship only with the examples that need Lean core alone.
From this directory, after `cache get`, the main README's [Examples](../../README.md#examples)
section gives the dry run (`prove … --execute-only`, which also runs on a Mac), and its
[Expected cost](../../README.md#expected-cost) table the size and the proving time of the full
proof on a Linux host. [VERIFYING.md](../../VERIFYING.md#the-ethlib-example) has the `prove` and
`verify` commands for the round trip.
