#!/usr/bin/env bash
# Build the Lean fixtures and export every variant with Lean v4.36.0's built-in `leanexport`.
# Usage: gen_exports.sh <out-dir>     (needs elan with leanprover/lean4:v4.36.0)
# Writes <out-dir>/<sample>-<variant>.ndjson and <sample>-<variant>.axioms.txt (#print axioms).
set -euo pipefail
OUT=${1:?usage: gen_exports.sh <out-dir>}
HERE=$(cd "$(dirname "$0")/.." && pwd)
FIX=$HERE/fixtures/lean
TC=${LEAN_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
export PATH=$TC/bin:$HOME/.elan/bin:$PATH
mkdir -p "$OUT"

# sample variant module theorem-names...
CASES=(
  "T1 solution MyProof Foo.my_add_comm"
  "T1 challenge Challenge Foo.my_add_comm"
  "T1 wrongstmt NegWrongStmt Foo.my_add_comm"
  "T1 sorryhelper NegSorryHelper Foo.my_add_comm"
  "T1 axiom NegAxiom Foo.my_add_comm"
  "T1 nativedecide NegNativeDecide Foo.my_add_comm"
  "T1 altproof AltProof Foo.my_add_comm"
  "T1 implicit NegImplicit Foo.my_add_comm"
  "T1 axiomtarget NegAxiomTarget Foo.my_add_comm"
  "T1 opaquetarget NegOpaqueTarget Foo.my_add_comm"
  "T1 deftarget NegDefTarget Foo.my_add_comm"
  "T1 unusedaxiom NegUnusedAxiom Foo.my_add_comm Foo.junk"
  "T1 missing NegMissing Foo.my_add_comm'"
  "T1 challengealt ChallengeAlt Foo.my_add_comm"
  "T1 forgedenv NegForgedEnv Foo.my_add_comm"
  "T1 boom Boom Foo.boom"
  "T1 unsafebase NegUnsafeBase Foo.my_add_comm True.intro"
  "T1 posinductives PosInductives Foo.my_add_comm"
  "T1 privinductive PrivInductive Foo.my_add_comm"
  "T2 solution MyProof Bar.sumList_reverse"
  "T2 challenge Challenge Bar.sumList_reverse"
  "T2 wrongstmt NegWrongStmt Bar.sumList_reverse"
  "T2 sorryhelper NegSorryHelper Bar.sumList_reverse"
  "T2 axiom NegAxiom Bar.sumList_reverse"
  "T2 nativedecide NegNativeDecide Bar.sumList_reverse"
  "T2 replacedef NegReplaceDef Bar.sumList_reverse"
  "T2dup solution MyProof Bar.sumList_reverse"
  "T2dup challenge Challenge Bar.sumList_reverse"
)

for s in T1 T2 T2dup; do
  # Some variants (none currently) may fail to elaborate; lake build reports them, exports below catch it.
  (cd "$FIX/$s" && lake build 2>&1 | tail -3) || true
done

for c in "${CASES[@]}"; do
  read -r s v m thms <<<"$c"
  out=$OUT/$s-$v.ndjson
  # shellcheck disable=SC2086
  if LEAN_PATH=$FIX/$s/.lake/build/lib/lean leanexport "$m" -- $thms >"$out" 2>"$out.err"; then
    rm -f "$out.err"
  else
    echo "EXPORT FAILED: $s-$v (see $out.err)"
  fi
  first=${thms%% *}
  printf 'import %s\n#print axioms %s\n' "$m" "$first" >"$FIX/$s/_ax_$v.lean"
  (cd "$FIX/$s" && lake env lean "_ax_$v.lean" >"$OUT/$s-$v.axioms.txt" 2>&1) || true
  rm -f "$FIX/$s/_ax_$v.lean"
  printf '%-18s %10s bytes  %s\n' "$s-$v" "$(stat -c %s "$out" 2>/dev/null || echo -)" "$(tr '\n' ' ' <"$OUT/$s-$v.axioms.txt" | cut -c1-120)"
done
# Comparator corpus: export Solution and Challenge with the names its config.json lists.
for p in "$HERE"/fixtures/comparator/*/; do
  n=$(basename "$p")
  (cd "$p" && lake build Solution Challenge 2>&1 | tail -2) || echo "BUILD FAILED: comparator/$n"
  names=$(python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])); print(" ".join(c.get("theorem_names",[])+c.get("definition_names",[])))' "$p/config.json")
  cm=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["challenge_module"])' "$p/config.json")
  for side in Solution:solution "$cm":challenge; do
    m=${side%%:*}; v=${side##*:}; out=$OUT/C-$n-$v.ndjson
    # shellcheck disable=SC2086
    if LEAN_PATH=$p/.lake/build/lib/lean leanexport "$m" -- $names >"$out" 2>"$out.err"; then rm -f "$out.err"
    else echo "EXPORT FAILED: C-$n-$v ($(head -c 200 "$out.err"))"; fi
    printf '%-40s %10s bytes\n' "C-$n-$v" "$(stat -c %s "$out")"
  done
done
# The two small examples: the split tests of pico-lean and of the statement crate read these.
for e in quick:Quick.eq_chain sum-list-reverse:Bar.sumList_reverse; do
  p=$HERE/../examples/${e%%:*}; out=$OUT/EX-${e%%:*}-MyProof.ndjson
  (cd "$p" && lake build MyProof 2>&1 | tail -1)
  LEAN_PATH=$p/.lake/build/lib/lean leanexport MyProof -- "${e##*:}" >"$out"
  printf '%-40s %10s bytes\n' "EX-${e%%:*}-MyProof" "$(stat -c %s "$out")"
done
(cd "$OUT" && sha256sum ./*.ndjson >SHA256SUMS)
