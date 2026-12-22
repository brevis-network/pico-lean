#!/usr/bin/env bash
# Derive the hand-corrupted exports from the clean ones gen_exports.sh wrote.
# Usage: gen_mutations.sh <exports-dir>     (writes <exports-dir>/M-*.ndjson)
set -euo pipefail
D=${1:?usage: gen_mutations.sh <exports-dir>}
T="python3 -I $(cd "$(dirname "$0")" && pwd)/export_tool.py"
H='_private.MyProof.0.Foo.helper'
# Wrong proof term: the target's value is another theorem's proof.
$T swap-value    "$D/T1-solution.ndjson" "$D/M-T1-swapvalue.ndjson"   --decl Foo.my_add_comm --from "$H._proof_1_1"
# Wrong proof term: the target's value is its own type.
$T value-to-type "$D/T1-solution.ndjson" "$D/M-T1-valuetype.ndjson"   --decl Foo.my_add_comm
# Target missing from an otherwise valid export.
$T drop-decl     "$D/T1-solution.ndjson" "$D/M-T1-droptarget.ndjson"  --decl Foo.my_add_comm
# Target retagged as an axiom (bypasses Lean entirely).
$T retag-axiom   "$D/T1-solution.ndjson" "$D/M-T1-retagaxiom.ndjson"  --decl Foo.my_add_comm
# Private helper renamed to a public Init name it does not match (shadowing).
$T rename        "$D/T1-solution.ndjson" "$D/M-T1-shadow.ndjson"      --name "$H" --to Nat.mul_left_comm
# A public definition with a changed body (must fail its Merkle path / non-membership).
$T swap-value    "$D/T2-solution.ndjson" "$D/M-T2-tamperpub.ndjson"   --decl List.reverse --from List.reverseAux
# A user axiom renamed to a whitelisted axiom name (type differs from the real `propext`).
$T rename        "$D/T1-axiom.ndjson"    "$D/M-T1-fakepropext.ndjson" --name Foo.helper_ax --to propext
# Export format versions the pinned nanoda refuses; a truncated export.
sed '1s/"format":{"version":"3.1.0"}/"format":{"version":"3.2.0"}/' "$D/T1-solution.ndjson" >"$D/M-T1-format32.ndjson"
head -n 600 "$D/T1-solution.ndjson" >"$D/M-T1-truncated.ndjson"
sed '1s/"format":{"version":"3.1.0"}/"format":{"version":"3.0.9"}/' "$D/T1-solution.ndjson" >"$D/M-T1-format309.ndjson"
# a single-component axiom name spelled like a whitelisted one.
$T rename        "$D/T1-axiom.ndjson"    "$D/M-T1-atomicchoice.ndjson" --name Foo.helper_ax --to Classical.choice --atomic
# extra member in a public inductive block.
$T add-recursor  "$D/T1-solution.ndjson" "$D/M-T1-natrec2.ndjson"     --block Nat
$T add-ctor      "$D/T1-solution.ndjson" "$D/M-T1-natctor.ndjson"     --block Nat
# a private inductive's constructor renamed to a public name.
$T rename        "$D/T1-privinductive.ndjson" "$D/M-T1-ctorshadow.ndjson" --name _private.PrivInductive.0.Foo.Tok.a --to Nat.mul_left_comm
# private names at the ends of the sort order (positive: must still be accepted).
$T rename        "$D/T1-solution.ndjson" "$D/M-T1-lowname.ndjson"     --name "$H" --to $'\x01lo' --atomic
$T rename        "$D/T1-solution.ndjson" "$D/M-T1-highname.ndjson"    --name "$H" --to $'\U0010FFFFhi' --atomic
# a public theorem's proof body replaced (must be ignored: public theorems load without value).
$T swap-value    "$D/T1-altproof.ndjson" "$D/M-T1-pubthmvalue.ndjson" --decl Nat.add_comm --from Nat.succ_ne_zero 2>/dev/null \
  || $T value-to-type "$D/T1-altproof.ndjson" "$D/M-T1-pubthmvalue.ndjson" --decl Nat.add_comm
# target proved by unsafeCast.
$T craft-unsafe  "$D/T1-unsafebase.ndjson" "$D/M-T1-unsafecast.ndjson" --decl Foo.my_add_comm --flag unsafe
$T craft-unsafe  "$D/T1-unsafebase.ndjson" "$D/M-T1-unsafecast-safeflag.ndjson" --decl Foo.my_add_comm --flag safe
# loose bvar 65535; very deep term.
$T bvar-thm      "$D/T1-solution.ndjson" "$D/M-T1-bvar65535.ndjson"   --like Foo.my_add_comm
$T deep-thm      "$D/T1-solution.ndjson" "$D/M-T1-deep200k.ndjson"    --like Foo.my_add_comm --depth 200000
# the same private declaration twice.
$T dup-decl      "$D/T1-solution.ndjson" "$D/M-T1-dupdecl.ndjson"     --decl "$H"
(cd "$D" && sha256sum ./*.ndjson >SHA256SUMS)
ls -l "$D"/M-*.ndjson
