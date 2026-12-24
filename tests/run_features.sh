#!/usr/bin/env bash
# Dry-run every theorem of tests/fixtures/lean/Features with each checker and compare with the
# table below. Each theorem is a proof Lean v4.36.0 accepts, written to exercise one feature of a
# kernel checker; the table says which guest accepts it, and why a guest refuses. No proof is made.
#
#   <theorem> <nanoda|both> <ok|DIFFERS> expected=<...> observed=<...> <cycles> <chunks>
#
# Observed is `accept` when the guest committed the challenge's statement, `refuse:<reason>` when
# the native precheck stopped the proof for a reason the table knows, `refuse:other` when it
# rejected it for another one, and `ERROR` for anything else (no binary, a failed build, a
# timeout). Exit status 1 if any row differs from the table or no row ran.
#
# Environment:
#   PL  pico-lean binary                      (default: pico-lean on PATH)
#   W   scratch directory for the project copy and the outputs (default: a temporary directory)
# Usage: run_features.sh [name-regex]
set -uo pipefail
ulimit -c 0   # a refused case can abort the precheck child; leave no core dump
PL=${PL:-pico-lean}
ONLY=${1:-.}
HERE=$(cd "$(dirname "$0")" && pwd)
if [[ -z ${W:-} ]]; then
  W=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-features.XXXXXXXX")
  trap 'rm -rf "$W"' EXIT
fi
mkdir -p "$W"
rm -rf "$W/Features"
cp -r "$HERE/fixtures/lean/Features" "$W/Features"

# theorem                  default guest   second guest
TABLE="
unfold_private_theorem     accept          refuse:conron
have_rfl_small             accept          accept
have_rfl_big               accept          refuse:stack
have_eta                   accept          accept
string_literal             accept          accept
string_length              accept          accept
nat_literals               accept          accept
nat_gcd                    accept          accept
private_structure          accept          accept
private_family             accept          accept
private_mutual             accept          accept
private_nested             accept          accept
quotient                   accept          accept
proj_family                accept          accept
long_list                  accept          accept
deep_term                  accept          accept
universe_poly              accept          accept
wf_private                 accept          accept
classical                  accept          accept
bitvec                     accept          accept
"
# The reasons, as the precheck's private log states them:
#   conron  con-ron rejects the proof. `unfold_private_theorem` checks only if the proof of a
#           private theorem is unfolded, which con-ron never does.
#   heap    the check of one declaration takes more than the guest's heap. No row at present:
#           `have_rfl_big`, a `have` proved by `rfl` and used at a large term
#           (https://github.com/leanprover/con-leche/issues/25), took gigabytes while nanoda
#           substituted the value into the body; typing the body under a let-local, as Lean's
#           kernel does, it is accepted. Under the plain command a proof that is only too large
#           for one run is made in several parts and not refused: so for the default guest a
#           row with this reason is held to the refusal of one declaration alone, which no cut
#           helps.
#   stack   the checker overflows its stack: con-ron on `have_rfl_big`.
#   defeq   nanoda's `assertion failed: self.def_eq(u, v)`. No row at present: `have_eta`, a
#           `have` whose declared type differs from its value's type by structure eta, failed it
#           before nanoda typed `let` as Lean's kernel does.
reason_pattern() {
  case $1 in
    conron) echo 'con-ron: check: rejected' ;;
    stack) echo 'has overflowed its stack' ;;
    defeq) echo 'assertion failed: self\.def_eq' ;;
  esac
}

fails=0; rows=0
cd "$W/Features" || exit 1
while read -r thm want_nanoda want_both; do
  [[ -z $thm || ! $thm =~ $ONLY ]] && continue
  for checker in nanoda both; do
    want=$want_nanoda; [[ $checker == both ]] && want=$want_both
    out=$W/$thm-$checker
    rm -rf "$out"
    "$PL" prove MyProof.lean --theorem "Features.$thm" --challenge Challenge.lean \
      --out "$out" --execute-only --checker "$checker" \
      --precheck-timeout 300 >"$out.log" 2>&1
    if grep -q "matches the challenge's: true" "$out.log"; then
      got=accept
    elif grep -q 'the guest would run out of heap' "$out.log"; then
      got=refuse:heap
      # Under the default a run over the heap is a refusal only for one declaration alone, and
      # then at once: not after a check in several parts was tried.
      if [[ $checker == nanoda ]] && { ! grep -q 'on one declaration alone' "$out.log" ||
          [[ -e $out/private/split ]]; }; then
        got=ERROR
      fi
    elif grep -q 'native precheck rejected the proof' "$out.log"; then
      got=refuse:other
      for reason in conron stack defeq; do
        if grep -qE "$(reason_pattern $reason)" "$out/private/precheck.log" 2>/dev/null; then got=refuse:$reason; break; fi
      done
    else
      got=ERROR
    fi
    cost=$(grep -oE 'executed: [0-9]+ cycle\(s\) in [0-9]+ chunk' "$out.log" | grep -oE '[0-9]+' | tr '\n' ' ')
    verdict=ok
    if [[ $got != "$want" ]]; then verdict=DIFFERS; fails=$((fails + 1)); fi
    rows=$((rows + 1))
    printf '%-24s %-6s %-7s expected=%-13s observed=%-13s %s\n' "$thm" "$checker" "$verdict" "$want" "$got" "$cost"
  done
done <<<"$TABLE"
if [[ $rows == 0 ]]; then echo "no theorem matches '$ONLY'" >&2; exit 1; fi
exit $((fails > 0))
