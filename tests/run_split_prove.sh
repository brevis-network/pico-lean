#!/usr/bin/env bash
# Proofs made in several parts, through the CLI, with real proofs (tests/MATRIX.md, "Split proofs
# (proved)"): a split proof of examples/quick and its verification, the two steps as commands of
# their own, and the refusal of leaf proofs the aggregator does not claim. Slow: every case that
# proves takes minutes on a CPU host, about an hour in all on 64 threads.
# Prints one line per case: <id> <PASS|FAIL> <note>. Exit status 1 if any case fails.
#
# Each wrong leaf proof is given to `aggregate` twice: with pico-lean's own comparison of the
# aggregator's claims with the leaf proofs (it must be refused at once, by leaf), and with that
# comparison off (`--fault split-unchecked:own`), where the proof system has to refuse: the
# aggregator's tree is proved and its root does not verify.
#
# Environment:
#   PL     pico-lean built with `--features test-faults` and without `cuda`   (required)
#   W      scratch dir                                    (default: ./split-prove-work)
#   PROVE  extra arguments of every proving command, such as "--threads 64 --concurrency 2"
#   OTHER_PROGRAM  optional: a command `<cmd> <bytes file> <out file>` that proves, in whitelist
#          mode at the pinned Pico revision, a program other than the leaf that commits the bytes
#          of the first file, and writes the root envelope (v3) of that proof to the second.
#          Without it the case of a leaf proof of another program (SR1) is skipped.
set -uo pipefail
ulimit -c 0
HERE=$(cd "$(dirname "$0")" && pwd)
: "${PL:?set PL to the pico-lean binary}"
W=${W:-$PWD/split-prove-work}
mkdir -p "$W"
read -r -a PROVE <<<"${PROVE:-}"
FAILS=0

record() { # id ok note
  local verdict=PASS
  if [[ $2 != 1 ]]; then verdict=FAIL; FAILS=$((FAILS + 1)); fi
  printf '%-12s %-5s %s\n' "$1" "$verdict" "$3"
}
say() { echo "---- $* ($(date -u +%H:%M:%S))"; }

rm -rf "$W/quick"; cp -r "$HERE/../examples/quick" "$W/quick"
Q=$W/quick; QT=Quick.eq_chain
SPLIT=(--split always --split-cycles 1000000)
AGG=$("$PL" vkey --program agg 2>/dev/null)
SINGLE=$("$PL" vkey --program single 2>/dev/null)
LEAF=$("$PL" vkey --program leaf 2>/dev/null)

# prove_quick <out> <args...>: `prove` on the example; sets RC.
prove_quick() {
  local out=$1; shift
  mkdir -p "$(dirname "$out")"
  (cd "$Q" && "$PL" prove MyProof.lean --theorem $QT --challenge Challenge.lean --out "$out" "$@") \
    >"$out.stdout" 2>"$out.stderr"
  RC=$?
}
# verify_quick <public dir> <vkey args...>: sets RC; the output is in $W/verify.out.
verify_quick() {
  local pub=$1; shift
  (cd "$Q" && "$PL" verify "$pub" --challenge Challenge.lean --theorem $QT "$@") >"$W/verify.out" 2>&1
  RC=$?
}
L1=private/split/leaf-000000-000001

# SV1: one command proves the two leaves and the aggregator; the proof verifies with the
# aggregator's id.
say "SV1: prove --split"
A=$W/a/out
prove_quick "$A" "${SPLIT[@]}" "${PROVE[@]}"
ok=0
if [[ $RC == 0 ]] && grep -q 'in 2 leaf proof(s) and an aggregator proof' "$A.stdout"; then
  verify_quick "$A/public" --vkey "$AGG"
  [[ $RC == 0 ]] && grep -q '^VERIFIED' "$W/verify.out" && ok=1
fi
record SV1 $ok "prove --split always, 2 leaves: verify rc=$RC $(grep -E '^error' "$A.stderr" | cut -c1-90)"

# SV2: the id of such a proof is the aggregator's alone.
verify_quick "$A/public" --vkey "$SINGLE"; r1=$RC
verify_quick "$A/public" --vkey "$LEAF"; r2=$RC
verify_quick "$A/public" --vkey "$SINGLE" --vkey "$AGG"; r3=$RC
ok=0; [[ $r1 == 3 && $r2 == 3 && $r3 == 0 ]] && ok=1
record SV2 $ok "verify with the single-run id rc=$r1, the leaf's rc=$r2, both single and aggregator rc=$r3"

# SV3: the leaves are not proved twice: `prove-leaf` on the finished run finds both proofs.
"$PL" prove-leaf "$A" "${PROVE[@]}" >"$W/sv3.stdout" 2>"$W/sv3.stderr"; RC=$?
ok=0
[[ $RC == 0 && $(grep -c 'verifies; not proved again' "$W/sv3.stderr") == 2 ]] &&
  ! grep -q 'proving' "$W/sv3.stderr" && ok=1
record SV3 $ok "prove-leaf on a finished run: rc=$RC, $(grep -c 'not proved again' "$W/sv3.stderr") leaf proof(s) found"

# SV4: the unsplit proof of the same theorem commits the same bytes but for the checker id
# (bytes 4..36), and is not accepted under the aggregator's id.
say "SV4: the unsplit proof"
U=$W/u/out
prove_quick "$U" --split never "${PROVE[@]}"; rp=$RC
verify_quick "$U/public" --vkey "$SINGLE"; r1=$RC
verify_quick "$U/public" --vkey "$AGG"; r2=$RC
same_but_checker_id() { # <committed A> <committed B>
  python3 -I - "$1" "$2" <<'PY'
import sys
a, b = (open(p, 'rb').read() for p in sys.argv[1:3])
sys.exit(0 if a[:4] == b[:4] and a[36:] == b[36:] and a[4:36] != b[4:36] else 1)
PY
}
ok=0
[[ $rp == 0 && $r1 == 0 && $r2 == 3 ]] &&
  same_but_checker_id "$U/public/committed.bin" "$A/public/committed.bin" && ok=1
record SV4 $ok "unsplit: prove rc=$rp, verify with its own id rc=$r1, with the aggregator's rc=$r2; same committed bytes but for the checker id"

# SX1: the files of the split proof laid out as a chain of segments are refused, as are the
# files of the unsplit proof: neither commits a segment statement. A chain is verified under one
# program id: under the proof's own id its committed bytes are refused, under the other the proof.
say "SX1: a proof in one piece in the chain's layout"
chain_of_one() { # src own-id other-id
  local X=$W/x1/$(basename "$(dirname "$1")"); rm -rf "$X"; mkdir -p "$X/public/segments/0000"
  cp "$1/public/bundle.bin" "$X/public/"
  cp "$1/public/proof.bin" "$1/public/committed.bin" "$X/public/segments/0000/"
  verify_quick "$X/public" --vkey "$2"; r_own=$RC
  [[ $r_own == 5 ]] && grep -q 'committed bytes' "$W/verify.out" || return 1
  verify_quick "$X/public" --vkey "$3"; r_other=$RC
  [[ $r_other != 0 ]]
}
ok=1
chain_of_one "$A" "$AGG" "$SINGLE" || ok=0; note="split: own id rc=$r_own, other rc=$r_other"
chain_of_one "$U" "$SINGLE" "$AGG" || ok=0; note="$note; unsplit: own id rc=$r_own, other rc=$r_other"
record SX1 $ok "a one-segment chain of a proof in one piece is refused ($note)"

# SX2: a chained proof (no --split) verifies under the single-run id only, and a segment of it in
# the place of a proof in one piece is refused: its committed bytes are no statement of one run or
# of a split. examples/quick takes one chunk and is never chained, so this is sum-list-reverse
# (17 chunks) in segments of at most 9.
say "SX2: a chained proof"
rm -rf "$W/sum-list-reverse"; cp -r "$HERE/../examples/sum-list-reverse" "$W/sum-list-reverse"
SL=$W/sum-list-reverse; SLT=Bar.sumList_reverse
verify_sl() { # <public dir> <vkey args...>: sets RC
  local pub=$1; shift
  (cd "$SL" && "$PL" verify "$pub" --challenge Challenge.lean --theorem $SLT "$@") >"$W/verify.out" 2>&1
  RC=$?
}
N=$W/n/out; mkdir -p "$W/n"
(cd "$SL" && "$PL" prove MyProof.lean --theorem $SLT --challenge Challenge.lean --out "$N" \
  --segment-chunks 9 "${PROVE[@]}") >"$N.stdout" 2>"$N.stderr"
rp=$?
segments=$(ls -d "$N"/public/segments/*/ 2>/dev/null | wc -l)
verify_sl "$N/public" --vkey "$SINGLE"; r1=$RC
verify_sl "$N/public" --vkey "$AGG"; r2=$RC
X=$W/x2/out; rm -rf "$X"; mkdir -p "$X/public"
cp "$N/public/bundle.bin" "$X/public/"
cp "$N/public/segments/0000/proof.bin" "$N/public/segments/0000/committed.bin" "$X/public/"
verify_sl "$X/public" --vkey "$SINGLE" --vkey "$AGG"; r3=$RC
ok=0
[[ $rp == 0 && $segments -ge 2 && $r1 == 0 && $r2 == 3 && $r3 == 5 ]] && ok=1
record SX2 $ok "chain of $segments segment(s): prove rc=$rp, verify with the single-run id rc=$r1, with the aggregator's rc=$r2; one segment as a proof in one piece rc=$r3"

# Leaf proofs the aggregator of run A does not claim.
# B: the same split planned again (other salts), leaf 1 proved.
say "inputs: a second run of the split, and one under another public environment"
B=$W/b/out
prove_quick "$B" "${SPLIT[@]}" --execute-only
"$PL" prove-leaf "$B" --leaf 1 "${PROVE[@]}" >"$W/b.stdout" 2>"$W/b.stderr"; rb=$RC$?
# C: the same split under another public environment (one more public module), leaf 1 proved.
C=$W/c/out
prove_quick "$C" "${SPLIT[@]}" --execute-only --public-module Std.Data.HashMap.Basic
"$PL" prove-leaf "$C" --leaf 1 "${PROVE[@]}" >"$W/c.stdout" 2>"$W/c.stderr"; rc_=$RC$?
ok=0
[[ $rb == 00 && $rc_ == 00 && -f $B/$L1/root.v3 && -f $C/$L1/root.v3 ]] &&
  ! cmp -s "$B/$L1/record.bin" "$A/$L1/record.bin" &&
  ! cmp -s "$C/private/split/statement.bin" "$A/private/split/statement.bin" && ok=1
record SR:inputs $ok "a leaf of another run (rc $rb) and of another public environment (rc $rc_)"
# O: another program that committed exactly leaf 1's record of run A.
OTHER=
if [[ -n ${OTHER_PROGRAM:-} ]]; then
  if $OTHER_PROGRAM "$A/$L1/record.bin" "$W/other.root.v3" >"$W/other.log" 2>&1 && [[ -s $W/other.root.v3 ]]; then
    OTHER=$W/other.root.v3
  else
    record SR1:input 0 "OTHER_PROGRAM made no root envelope (see $W/other.log)"
  fi
fi

# refuse <id> <pattern> <fault args...>: `aggregate` on a copy of run A must fail with a message
# that matches, and leave no proof in public/.
R=$W/r/out
rm -rf "$W/r"; mkdir -p "$W/r"; cp -r "$A" "$R"
refuse() {
  local id=$1 pattern=$2; shift 2
  local t0=$SECONDS
  "$PL" aggregate "$R" "${PROVE[@]}" "$@" >"$W/r/$id.stdout" 2>"$W/r/$id.stderr"; RC=$?
  local ok=0
  [[ $RC != 0 && ! -e $R/public/proof.bin ]] && grep -qE "$pattern" "$W/r/$id.stderr" && ok=1
  record "$id" $ok "rc=$RC in $((SECONDS - t0)) s: $(grep -E '^error' "$W/r/$id.stderr" | cut -c1-230)"
}
UNCHECKED=(--fault split-unchecked:own)
ROOT='stopped at \[root verify\]'

say "refusals with pico-lean's own checks: at once, by leaf"
[[ -n $OTHER ]] && refuse SR1 'leaf 1 of 2.*proof of another program' --fault "leaf-root:1=$OTHER"
refuse SR2 'leaf 1 of 2.*committed another record' --fault "leaf-root:1=$B/$L1/root.v3"
refuse SR3 'leaf 1 of 2.*is the proof of leaf 2' --fault leaf-roots-swap:1,2
refuse SR4 'claims 2 leaf proof\(s\) and 1 are given' --fault leaf-root-drop:2
refuse SR5 'leaf 1 of 2.*committed another record' --fault "leaf-root:1=$C/$L1/root.v3"

say "the same without them: the aggregator's tree is proved and its root must not verify"
[[ -n $OTHER ]] && refuse SR1:proved "$ROOT" --fault "leaf-root:1=$OTHER" "${UNCHECKED[@]}"
refuse SR2:proved "$ROOT" --fault "leaf-root:1=$B/$L1/root.v3" "${UNCHECKED[@]}"
refuse SR3:proved "$ROOT" --fault leaf-roots-swap:1,2 "${UNCHECKED[@]}"
refuse SR4:proved "$ROOT" --fault leaf-root-drop:2 "${UNCHECKED[@]}"
refuse SR5:proved "$ROOT" --fault "leaf-root:1=$C/$L1/root.v3" "${UNCHECKED[@]}"
# The other wrong way: the aggregator's own leaves carry the digest the guest committed. Pico's
# host-side check of the seam refuses before the tree; with that check off too, the tree does.
refuse SR6:seam 'stopped at \[combine tree\].*do not start the deferred chain' \
  --fault leaf-roots-swap:1,2 "${UNCHECKED[@]}" --fault split-chain:guest
refuse SR6:tree 'stopped at \[(combine tree|root verify)\]' \
  --fault leaf-roots-swap:1,2 --fault split-unchecked:pico --fault split-chain:guest

# SC: the control. With no fault the same command proves, and the proof verifies.
say "SC: control"
"$PL" aggregate "$R" "${PROVE[@]}" >"$W/r/SC.stdout" 2>"$W/r/SC.stderr"; ra=$?
verify_quick "$R/public" --vkey "$AGG"
ok=0; [[ $ra == 0 && $RC == 0 ]] && ok=1
record SC $ok "aggregate with no fault rc=$ra, verify rc=$RC"

# SV5: a run made by the three commands of their own: plan (B, above), the remaining leaf, the
# aggregator. It verifies, with other leaf records than run A and the same statement.
say "SV5: prove-leaf and aggregate on the stored split"
"$PL" prove-leaf "$B" "${PROVE[@]}" >"$W/sv5.stdout" 2>"$W/sv5.stderr"; r1=$?
"$PL" aggregate "$B" "${PROVE[@]}" >>"$W/sv5.stdout" 2>>"$W/sv5.stderr"; r2=$?
verify_quick "$B/public" --vkey "$AGG"
ok=0
[[ $r1 == 0 && $r2 == 0 && $RC == 0 && $(grep -c 'not proved again' "$W/sv5.stderr") == 1 ]] &&
  cmp -s "$B/public/committed.bin" "$A/public/committed.bin" && ok=1
record SV5 $ok "prove-leaf rc=$r1 (leaf 1 found, leaf 2 proved), aggregate rc=$r2, verify rc=$RC"

echo "---- $FAILS failed"
[[ $FAILS == 0 ]]
