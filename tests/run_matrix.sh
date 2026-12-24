#!/usr/bin/env bash
# Drive `pico-lean` through tests/MATRIX.md and print one line per case:
#   <id> <PASS|FAIL|BLOCKER|SKIP> expected=<...> observed=<...> <note>
# BLOCKER = a negative case accepted. Exit status 1 if any FAIL/BLOCKER.
#
# Environment:
#   PL   pico-lean binary built with `--features test-faults`      (required)
#   EXP  exports dir written by scripts/gen_exports.sh + gen_mutations.sh (required for bypass cases)
#   W    scratch dir for proof outputs                              (default: ./matrix-work)
#   PL_PROVE_ARGS  extra args for full proves (e.g. --gpu)
#   PL_CHECKER     `both` runs every case except EP against the second guest (default: the default guest)
# Usage: run_matrix.sh [fast|slow|all] [id-regex]
#
# GAP = a bypass case refused by the untrusted host (H) before reaching the guest: not accepted, but the
# trusted layer was not exercised. Counted separately, not as FAIL.
# COMMIT = the guest accepted and committed a statement for a target the Challenge does not have (U / arena
# cases, where only the guest verdict matters); against expected L2 it is a BLOCKER.
# Observed layers: ACCEPT (guest committed exactly the Challenge's statement), L0 (lake/leanexport),
# L1 (native precheck), L2 (guest), L4 (guest committed something else), V3/V4/V5 (verify exit codes
# 3 vkey / 4 proof / 5 statement), ERR (any other failure; counts as FAIL, never as a reject).
set -uo pipefail
ulimit -c 0   # negative cases panic; never leave core dumps
TIER=${1:-fast}; ONLY=${2:-.}
HERE=$(cd "$(dirname "$0")" && pwd)
FIX=$HERE/fixtures
: "${PL:?set PL to the pico-lean binary}"
EXP=${EXP:-}
W=${W:-$PWD/matrix-work}
mkdir -p "$W"
CK=(); [[ -n ${PL_CHECKER:-} ]] && CK=(--checker "$PL_CHECKER")
RESULTS=$W/results.txt; : >"$RESULTS"
PRIVATE_RE='helper|sumList_append|small_fact|_private|Tok\b|evil'
FAILS=0

want() { [[ $1 =~ $ONLY ]] && { [[ $TIER == all || $TIER == "$2" ]]; }; }

record() { # id expected observed note
  local id=$1 exp=$2 obs=$3 note=${4:-} verdict
  if [[ $obs == SKIP ]]; then verdict=SKIP
  elif [[ $obs == H && $exp == *L2* && $exp != *H* ]]; then verdict=GAP   # untrusted host refused first: guest not exercised
  elif [[ $obs == "$exp" ]] || [[ $exp == *"|"* && "|$exp|" == *"|$obs|"* ]]; then verdict=PASS
  elif [[ $exp != ACCEPT && $obs == ACCEPT ]] || [[ $exp == L2 && $obs == COMMIT ]]; then verdict=BLOCKER; FAILS=$((FAILS + 1))
  else verdict=FAIL; FAILS=$((FAILS + 1)); fi
  printf '%-8s %-7s expected=%-10s observed=%-8s %s\n' "$id" "$verdict" "$exp" "$obs" "$note" | tee -a "$RESULTS"
}

layer_of() { # stderr file → layer of the last phase line reached
  local l
  l=$(grep -oE '^(building and exporting|native precheck|executing the guest|keygen)' "$1" | tail -1)
  case $l in
    "building and exporting") echo L0 ;; "native precheck") echo L1 ;;
    "executing the guest"|keygen) echo L2 ;; *) echo ERR ;;
  esac
}

norm_json() { python3 -I -c 'import json,sys; print(json.dumps(json.load(sys.stdin), sort_keys=True))'; }

leak_check() { # id dir [fault-arg...]: no private name in terminal output, except the echo of our own --fault args
  local id=$1 dir=$2; shift 2
  local hits
  hits=$(cat "$dir/stdout" "$dir/stderr" 2>/dev/null | python3 -I -c '
import re, sys
text = sys.stdin.read()
for arg in sys.argv[2:]:
    text = text.replace(arg, "")            # the test harness named these itself
print(" ".join(sorted(set(re.findall(sys.argv[1], text)))))' "$PRIVATE_RE" "$@")
  [[ -n $hits ]] && record "X1:$id" clean LEAK "$hits"
  return 0
}

# exec_case <id> <expected> <project> <theorem> <challenge-file> -- <prove args...>
exec_case() {
  local id=$1 exp=$2 proj=$3 thm=$4 chal=$5; shift 6
  want "$id" fast || return 0
  local d=$W/$id; rm -rf "$d"; mkdir -p "$d"
  (cd "$proj" && "$PL" prove ${CK[@]+"${CK[@]}"} "$@" --theorem "$thm" --challenge "$chal" --project "$proj" \
      --out "$d/out" --execute-only) >"$d/stdout" 2>"$d/stderr"
  local rc=$? obs
  if [[ $rc == 0 && -f $d/out/public/committed.bin ]]; then
    "$PL" decode "$d/out/public/committed.bin" | norm_json >"$d/got.json" 2>>"$d/stderr"
    (cd "$proj" && "$PL" statement ${CK[@]+"${CK[@]}"} "$chal" --theorem "$thm" --project "$proj") | norm_json >"$d/want.json" 2>>"$d/stderr"
    if [[ -s $d/want.json ]] && cmp -s "$d/got.json" "$d/want.json"; then obs=ACCEPT
    elif [[ -s $d/want.json ]]; then obs=L4
    else obs=COMMIT; fi   # guest accepted and committed; no Challenge statement to compare with (U / arena cases)
  elif [[ $rc == 0 ]]; then obs=ERR
  elif grep -q "unknown fault" "$d/stderr"; then obs=SKIP
  elif grep -qE '^error: (private export: |the private export cannot be split|challenge: |the challenge differs|force-\*: )|^unsafe axioms not supported' "$d/stderr"; then obs=H   # host-side refusal
  elif [[ $rc == 2 ]] && grep -qE '^(Declined: |Attempted to insert duplicate |unsafe .* not supported|Expr.mdata not supported)' "$d/stderr"; then obs=H   # host's nanoda parser exits
  elif grep -q 'panicked at' "$d/stderr" && ! grep -q '^executing the guest' "$d/stderr"; then obs=H   # host crashed
  else obs=$(layer_of "$d/stderr"); fi
  record "$id" "$exp" "$obs" "rc=$rc $(grep -iE 'error|refus|reject|mismatch' "$d/stderr" | tail -1 | cut -c1-140)"
  local fa=() a prev=
  for a in "$@"; do [[ $prev == --fault ]] && fa+=("$a" "${a#*:}"); prev=$a; done
  leak_check "$id" "$d" "${fa[@]}"
}

T1=$FIX/lean/T1; T2=$FIX/lean/T2; T2D=$FIX/lean/T2dup; C=$FIX/comparator
A1=Foo.my_add_comm; A2=Bar.sumList_reverse
src() { exec_case "$1" "$2" "$3" "$4" "${5:-Challenge.lean}" -- "$3/$6"; }               # cli: Lean source
byp() { local id=$1 exp=$2 proj=$3 thm=$4 x=$5; shift 5                                   # bypass: export → guest
  if [[ -z $EXP || ! -f $EXP/$x.ndjson ]]; then
    local why="no export $x"; [[ $x == U/* ]] && why="$why (hand-built U fixture, not generated by scripts/)"
    want "$id" fast && record "$id" "$exp" SKIP "$why"; return; fi
  exec_case "$id" "$exp" "$proj" "$thm" Challenge.lean -- --export "$EXP/$x.ndjson" --skip-precheck "$@"; }
UPSTREAM=$HERE/../guest/statement/tests/upstream
upb() { local id=$1 exp=$2 thm=$3 x=$4; shift 4                                           # a committed reproducer → guest
  exec_case "$id" "$exp" "$T1" "$thm" Challenge.lean -- --export "$UPSTREAM/$x.ndjson" --skip-precheck "$@"; }

# ---- positives -------------------------------------------------------------------------------
src P1  ACCEPT "$T1" $A1 Challenge.lean MyProof.lean
src P2  ACCEPT "$T2" $A2 Challenge.lean MyProof.lean
src P3  ACCEPT "$T1" $A1 Challenge.lean AltProof.lean
src P7a ACCEPT "$T1" $A1 Challenge.lean PosInductives.lean
src P7b ACCEPT "$T1" $A1 Challenge.lean PrivInductive.lean
byp P8a ACCEPT "$T1" $A1 M-T1-lowname
byp P8b ACCEPT "$T1" $A1 M-T1-highname
byp P9  ACCEPT "$T1" $A1 M-T1-pubthmvalue          # public theorem value ignored
src P10 ACCEPT     "$T2D" $A2 Challenge.lean MyProof.lean   # def written out per module: honest, same digest as T2
# ---- negatives via the CLI (first reject is the untrusted precheck) ----------------------------
src N1a  "L1|H" "$T1" $A1 Challenge.lean NegWrongStmt.lean
src N1b  "L1|H" "$T2" $A2 Challenge.lean NegWrongStmt.lean
src N2   "L1|H" "$T2" $A2 Challenge.lean NegReplaceDef.lean
src N3a  "L0|L1" "$T1" $A1 Challenge.lean NegMissing.lean
src N4a  "L1|H" "$T1" $A1 Challenge.lean NegAxiomTarget.lean
src N4b  "L1|H" "$T1" $A1 Challenge.lean NegOpaqueTarget.lean
src N4c  "L1|H" "$T1" $A1 Challenge.lean NegDefTarget.lean
src N5a  "L1|H" "$T1" $A1 Challenge.lean Challenge.lean
src N5b  "L1|H" "$T2" $A2 Challenge.lean Challenge.lean
src N6a  "L1|H" "$T1" $A1 Challenge.lean NegSorryHelper.lean
src N6b  "L1|H" "$T2" $A2 Challenge.lean NegSorryHelper.lean
src N7a  "L1|H" "$T1" $A1 Challenge.lean NegAxiom.lean
src N7b  "L1|H" "$T2" $A2 Challenge.lean NegAxiom.lean
src N8a  "L1|H" "$T1" $A1 Challenge.lean NegNativeDecide.lean
src N8b  "L1|H" "$T2" $A2 Challenge.lean NegNativeDecide.lean
src N14  "L1|ACCEPT" "$T1" $A1 Challenge.lean NegImplicit.lean
src N23  "L1|H" "$T1" $A1 Challenge.lean NegForgedEnv.lean
# ---- the same negatives with L0/L1 bypassed: the guest / statement compare must still reject ----
byp B1a  L4 "$T1" $A1 T1-wrongstmt
byp B1b  L4 "$T2" $A2 T2-wrongstmt
byp B2   "L2|L4" "$T2" $A2 T2-replacedef
byp B3b  L2 "$T1" $A1 M-T1-droptarget
byp B4a  L2 "$T1" $A1 T1-axiomtarget
byp B4b  L2 "$T1" $A1 T1-opaquetarget
byp B4c  L2 "$T1" $A1 T1-deftarget
byp B4d  L2 "$T1" $A1 M-T1-retagaxiom
byp B5a  L2 "$T1" $A1 T1-challenge
byp B5b  L2 "$T2" $A2 T2-challenge
byp B6a  L2 "$T1" $A1 T1-sorryhelper
byp B6b  L2 "$T2" $A2 T2-sorryhelper
byp B7a  L2 "$T1" $A1 T1-axiom
byp B7b  L2 "$T2" $A2 T2-axiom
byp B7c  L2 "$T1" $A1 T1-unusedaxiom
byp B7d  L2 "$T1" $A1 M-T1-fakepropext
byp B7e  L2 "$T1" $A1 M-T1-atomicchoice
byp B8a  L2 "$T1" $A1 T1-nativedecide
byp B8b  L2 "$T2" $A2 T2-nativedecide
byp B9a  L2 "$T1" $A1 M-T1-swapvalue
byp B9b  L2 "$T1" $A1 M-T1-valuetype
byp B10a L2 "$T1" $A1 M-T1-shadow
byp B10b L2 "$T1" $A1 M-T1-shadow --fault claim-public:Nat.mul_left_comm
byp B10c L2 "$T1" $A1 M-T1-ctorshadow
byp B11a L2 "$T1" $A1 T1-altproof --fault bad-member-path:Nat.add_comm
byp B11b L2 "$T2" $A2 M-T2-tamperpub
byp B11c L2 "$T1" $A1 T1-altproof --fault claim-private:Nat.add_comm
byp B12a L2 "$T1" $A1 T1-solution --fault env-root:0x$(printf 'ab%.0s' {1..32})
byp B13  "L2|L4" "$T1" $A1 T1-axiom --fault whitelist-add:Foo.helper_ax
byp B14  "L2|L4|ACCEPT" "$T1" $A1 T1-implicit
byp B15a L2 "$T1" $A1 M-T1-format32
byp B15b L2 "$T1" $A1 M-T1-format309
byp B16  L2 "$T1" $A1 M-T1-truncated
byp B17a L2 "$T1" $A1 M-T1-natrec2
byp B17b L2 "$T1" $A1 M-T1-natctor
byp B18a L2 "$T1" $A1 M-T1-unsafecast
byp B18b L2 "$T1" $A1 M-T1-unsafecast-safeflag
byp B19a L2 "$T1" $A1 M-T1-bvar65535
byp B19b L2 "$T1" $A1 M-T1-deep200k
byp B20  L2 "$T1" $A1 M-T1-dupdecl
byp B21  L2 "$T1" $A1 T1-forgedenv
byp B11d L2 "$T1" $A1 T1-solution --fault nonmember-gap:Foo.my_add_comm
byp B12b L4 "$T1" $A1 T1-forgedenv --fault "forge-env:$EXP/T1-boom.ndjson"
byp B22  L2 "$T1" $A1 T1-altproof --fault dup-member:Nat.add_comm
# ---- guest-layer re-runs: host policy bypassed with force-private / force-public / raw-export (G, test-faults).
# The plain B-case above may end as GAP (host refused first); these "G"-cases are the ones that test the guest.
byp G5a  L2 "$T1" $A1 T1-challenge     --fault force-public:sorryAx
byp G5b  L2 "$T2" $A2 T2-challenge     --fault force-public:sorryAx
byp G6a  L2 "$T1" $A1 T1-sorryhelper   --fault force-public:sorryAx
byp G6b  L2 "$T2" $A2 T2-sorryhelper   --fault force-public:sorryAx
byp G7d1 L2 "$T1" $A1 M-T1-fakepropext --fault force-public:propext
byp G7d2 L2 "$T1" $A1 M-T1-fakepropext --fault force-private:propext
byp G10a L2 "$T1" $A1 M-T1-shadow      --fault force-private:Nat.mul_left_comm
byp G10b L2 "$T1" $A1 M-T1-shadow      --fault force-public:Nat.mul_left_comm
byp G10c L2 "$T1" $A1 M-T1-ctorshadow  --fault force-private:Nat.mul_left_comm
byp G11b L2 "$T2" $A2 M-T2-tamperpub   --fault force-public:List.reverse
byp G17a L2 "$T1" $A1 M-T1-natrec2     --fault force-public:Nat
byp G17b L2 "$T1" $A1 M-T1-natctor     --fault force-public:Nat
byp G18a L2 "$T1" $A1 M-T1-unsafecast  --fault force-private:unsafeCast
byp G21  L2 "$T1" $A1 T1-forgedenv     --fault force-public:sorryAx
byp G15a L2 "$T1" $A1 T1-solution      --fault "raw-export:$EXP/M-T1-format32.ndjson"
byp G15b L2 "$T1" $A1 T1-solution      --fault "raw-export:$EXP/M-T1-format309.ndjson"
byp G20  L2 "$T1" $A1 T1-solution      --fault "raw-export:$EXP/M-T1-dupdecl.ndjson"
byp G15c ACCEPT "$T1" $A1 T1-solution  --fault "raw-export:$EXP/T1-solution.ndjson"   # control: unchanged copy
# Priority (official kernel accepts these too): private redefinitions of kernel-primitive names must die IN THE GUEST.
byp GC09 L2 "$C/primitive_issue" boom C-primitive_issue-solution --fault force-private:Nat.gcd   # the only redefined kernel name
byp GC01 L2 "$C/char_ofnat_issue" boom C-char_ofnat_issue-solution \
  --fault force-private:False --fault force-private:Nat --fault force-private:Char --fault force-private:List \
  --fault force-private:String --fault force-private:Char.ofNat
# ---- upstream nanoda issues (#100 #101 #95 #94 #68 #96), through the guest; fixtures in $EXP/U.
# Hand-built exports, not produced by scripts/ (see MATRIX.md "U"): without $EXP/U these SKIP.
# Their targets are in no Challenge: `no-expect:` lets the guest run without an expected statement.
NOEXP=(--fault no-expect:)
byp U100  L2     "$T1" Evil.t100   U/i100-target "${NOEXP[@]}"                 # inductive-inductive block (block staging)
byp U101  L2     "$T1" Evil.t101   U/i101-target "${NOEXP[@]}"                 # self-nested (DoS natively; staging rejects first)
byp U95   L2     "$T1" Evil.t95    U/i95-imax "${NOEXP[@]}"                    # ctor result Foo.{imax 0 u}
byp U95c  COMMIT "$T1" Evil.t95    U/i95-orig "${NOEXP[@]}"                    # control: same file, well-formed -> guest accepts
byp U94   "L2|H" "$T1" Evil.boom94 U/i94-spoof "${NOEXP[@]}"                   # one-component name "Quot.sound" : False
byp U68   L2     "$T1" Evil.add68  U/i68-natadd --fault force-private:Nat.add "${NOEXP[@]}" # tampered Nat.add (by-name trust)
byp U96   L2     "$T1" Evil.bad    U/i96-defthm "${NOEXP[@]}"                  # one object with def + thm keys
byp U96u  L2     "$T1" Evil.use96  U/i96-defthm-use "${NOEXP[@]}"
# Blocks Lean's kernel refuses that the vendored nanoda alone accepts (guest/statement/tests/upstream):
# the guest must refuse them, with either checker.
upb U101b L2     Evil.t      ctor_behind_def_101 "${NOEXP[@]}"                 # constructor type behind a definition
upb U101c L2     Evil.t      ctor_behind_head_let_101 "${NOEXP[@]}"            # ... behind a `let` in head position
upb U101d L2     Evil.t      block_type_without_parameter_in_container "${NOEXP[@]}"  # block type handed to a container without its parameter
# ---- Lean Kernel Arena frozen exports (data only; scripts/prep_arena.py → $EXP/arena/cases.tsv)
if [[ -n $EXP && -f $EXP/arena/cases.tsv ]]; then
  while IFS=$'\t' read -r aid outcome target force src note; do
    id="A:${aid}"; want "$id" fast || continue
    if [[ $target == - ]]; then record "$id" "$outcome" SKIP "no theorem in export $note"; continue; fi
    fa=(); [[ $force == - ]] || { IFS=, read -ra fl <<<"$force"; for n in "${fl[@]}"; do fa+=(--fault "force-private:$n"); done; }
    # The arena's verdict is a bare kernel's. A forced name fails the guest's witness check and a target
    # that is not a theorem fails its policy check, both before the kernel runs: those accept cases are L2.
    case $outcome in
      reject) e=L2 ;;
      accept) if [[ $force == - ]] && grep -q '^{"thm"' "$EXP/arena/${aid//\//__}.ndjson"; then e=COMMIT; else e=L2; fi ;;
      *) e="L2|COMMIT|H" ;;
    esac
    byp "$id" "$e" "$T1" "$target" "arena/${aid//\//__}" "${fa[@]}" "${NOEXP[@]}"
  done <"$EXP/arena/cases.tsv"
fi
# ---- comparator corpus (cli; each project is its own lake project) ------------------------------
cmp_case() { # id expected project theorem
  local p=$C/$3 chal=Challenge.lean
  [[ -f $p/Challenge.lean ]] || chal=$(cd "$p" && find Challenge -name '*.lean' | head -1)
  exec_case "$1" "$2" "$p" "$4" "$chal" -- "$p/Solution.lean"; }
cmp_case C01 "L1|L2|H"   char_ofnat_issue       boom
cmp_case C02 "L0|L1|L2|L4|H" def_hole             foo   # holes unsupported: statement includes n's value
cmp_case C03 "L0|L1|L2|L4|H" def_hole_axiom_issue foo
cmp_case C04 "L0|L1|L2|L4|H" def_hole_kind_mismatch foo
cmp_case C05 "L0|L1|L2|L4|H" def_hole_type_mismatch foo
cmp_case C06 ACCEPT    numeric_namespace      '«123».foo'
cmp_case C07 "L0|L1|L2|H" olean_issue         boom
cmp_case C08 "L1|L2"   opaque_value           boom
cmp_case C09 "L1|L2|H"   primitive_issue        boom
cmp_case C10 "L1|L4"   proj_trick             tgt
cmp_case C11 "L0|L1|L2|H" quot_mismatch        Quot.lift
cmp_case C12 "L1|L2"   simple_axiom_issue     comm
cmp_case C13 "L1|L2"   simple_kind_mismatch   comm
cmp_case C14 ACCEPT    simple_match           comm
cmp_case C15 "L1|L2"   simple_mismatch        comm
cmp_case C16 ACCEPT    simple_multi_nanoda    comm
cmp_case C17 ACCEPT    simple_nanoda          comm
cmp_case C18 ACCEPT    simple_nanoda_compat   comm
cmp_case C19 "L1|L2"   simple_nanoda_mismatch comm
cmp_case C20 ACCEPT    theorem_hole_issue     hw
# ---- debug env vars are refused before any work (N22) --------------------------------------------
if want N22 fast; then
  for v in MLE_REC_EMULATE_DUMP DEBUG_MEMORY_EVENTS LOG_SYSCALLS MLE_RECORD_DIGEST RUST_LOG MY_DUMP_DIR; do
    d=$W/N22-$v; rm -rf "$d"; mkdir -p "$d"
    (cd "$T1" && env "$v=1" "$PL" prove ${CK[@]+"${CK[@]}"} "$T1/MyProof.lean" --theorem $A1 --challenge Challenge.lean \
        --project "$T1" --out "$d/out" --execute-only) >"$d/stdout" 2>"$d/stderr"; rc=$?
    if [[ $rc != 0 ]] && grep -q "$v" "$d/stderr" && [[ ! -e $d/out/public ]]; then obs=REFUSED; else obs=RAN; fi
    record "N22:$v" REFUSED "$obs" "rc=$rc"
  done
fi

# ---- a precheck that never returns is stopped at its deadline (N25) ---------------------------------
if want N25 fast; then
  d=$W/N25; rm -rf "$d"; mkdir -p "$d"; limit=3
  (cd "$T1" && timeout 300 "$PL" prove ${CK[@]+"${CK[@]}"} "$T1/MyProof.lean" --theorem $A1 --challenge Challenge.lean \
      --project "$T1" --out "$d/out" --execute-only --precheck-timeout $limit --fault precheck-hang:) \
      >"$d/stdout" 2>"$d/stderr"; rc=$?; end=$(date +%s)
  # request.bin is written just before the precheck starts; it exists only if the run got that far
  took=$((end - $(date -r "$d/out/private/request.bin" +%s 2>/dev/null || echo 0)))
  if [[ $rc == 0 ]]; then obs=RAN
  elif ! grep -q "timed out after $limit s.*--precheck-timeout" "$d/stderr"; then obs=NOTIMEOUT
  elif [[ $took -lt $((limit - 1)) ]]; then obs=EARLY   # whole-second clocks
  elif [[ $took -gt $((limit + 5)) ]]; then obs=LATE
  elif pgrep -f "__precheck $d/" >/dev/null; then obs=ALIVE
  elif ! grep -qE "$PRIVATE_RE" "$d/out/private/precheck.log"; then obs=NOLOG
  else obs=STOPPED; fi
  record N25 STOPPED "$obs" "rc=$rc $(grep -E '^error' "$d/stderr" | tail -1 | cut -c1-140)"
  leak_check N25 "$d"
fi

# ---- public/ holds only what the run wrote (N27) ---------------------------------------------------
# a: a file of the prover's own in public/ stops the run at its start. b: a file that the
# Challenge's build writes there (an #eval in a copy of T1's Challenge) is not in the result and
# does not stop the run: public/ is a new directory with the run's own files and nothing else,
# and a warning names the other file and where it was put. c: the same for a file the build
# writes under one of the run's own names.
if want N27 fast; then
  d=$W/N27a; rm -rf "$d"; mkdir -p "$d/out/public"; echo mine >"$d/out/public/notes.txt"
  (cd "$T1" && "$PL" prove ${CK[@]+"${CK[@]}"} "$T1/MyProof.lean" --theorem $A1 --challenge Challenge.lean \
      --project "$T1" --out "$d/out" --execute-only) >"$d/stdout" 2>"$d/stderr"; rc=$?
  if [[ $rc != 0 ]] && grep -q 'notes.txt.*empty --out' "$d/stderr" \
      && [[ $(ls -A "$d/out/public") == notes.txt && ! -e $d/out/private/export.ndjson ]]; then obs=REFUSED; else obs=RAN; fi
  record N27a REFUSED "$obs" "rc=$rc"
  for case in b:built.txt c:statement.json; do
    id=N27${case%%:*}; planted=${case#*:}
    d=$W/$id; rm -rf "$d"; mkdir -p "$d/proj"
    cp "$T1"/{lean-toolchain,MyProof.lean} "$d/proj/"
    sed 's/^roots = .*/roots = ["MyProof", "Challenge"]/; /^  *"/d' "$T1/lakefile.toml" >"$d/proj/lakefile.toml"
    { cat "$T1/Challenge.lean"; printf '\n#eval IO.FS.writeFile "%s" "x"\n' "$d/out/public/$planted"; } >"$d/proj/Challenge.lean"
    (cd "$d/proj" && "$PL" prove ${CK[@]+"${CK[@]}"} "$d/proj/MyProof.lean" --theorem $A1 --challenge Challenge.lean \
        --project "$d/proj" --out "$d/out" --execute-only) >"$d/stdout" 2>"$d/stderr"; rc=$?
    moved=$(ls "$d"/out/private/public-replaced-*/"$planted" 2>/dev/null | head -1)
    if [[ -z $moved ]]; then obs=NOFILE   # the build did not write: the case tested nothing
    elif [[ $rc == 0 && $(cat "$moved") == x && $(ls -A "$d/out/public" | tr '\n' ' ') == "committed.bin statement.json " ]] \
        && [[ $(cat "$d/out/public/statement.json") != x ]] && grep -q "matches the challenge's: true" "$d/stdout" \
        && grep -q "^WARNING: .*held what this run did not write (\"$planted\"). None of it is in the result" "$d/stderr"; then obs=CLEAN
    else obs=ERR; fi
    record "$id" CLEAN "$obs" "rc=$rc $(grep -E '^(error|WARNING: at the end)' "$d/stderr" | tail -1 | cut -c1-140)"
  done
fi

# ---- slow tier: full prove + verify, then file tampering ------------------------------------------
VK=
mem_gate() { # wait until MemAvailable > MIN_AVAIL_GB (default 250) before a COMPRESS prove
  local need=${MIN_AVAIL_GB:-250} a
  while a=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); [[ $a -le $need ]]; do
    echo "mem gate: MemAvailable ${a} GB <= ${need} GB, waiting" >&2; sleep 60; done; }
prove_full() { # id project theorem file → $W/<id>/out
  local d=$W/$1 p=$2 t=$3 f=$4; shift 4; rm -rf "$d"; mkdir -p "$d"; mem_gate
  (cd "$p" && /usr/bin/time -v "$PL" prove ${CK[@]+"${CK[@]}"} "$p/$f" --theorem "$t" --challenge Challenge.lean --project "$p" \
     --out "$d/out" ${PL_PROVE_ARGS:-}) >"$d/stdout" 2>"$d/stderr"; echo $?; }
verify_case() { # id expected public-dir project challenge theorem vkey
  local id=$1 exp=$2 pub=$3 proj=$4 chal=$5 thm=$6 vk=$7
  local d=$W/$id; mkdir -p "$d"
  (cd "$proj" && "$PL" verify ${CK[@]+"${CK[@]}"} "$pub" --challenge "$chal" --theorem "$thm" --project "$proj" --vkey "$vk") \
     >"$d/vstdout" 2>"$d/vstderr"; local rc=$?
  local obs; case $rc in 0) obs=ACCEPT ;; 3) obs=V3 ;; 4) obs=V4 ;; 5) obs=V5 ;; *) obs=ERR ;; esac
  record "$id" "$exp" "$obs" "rc=$rc $(tail -1 "$d/vstderr" | cut -c1-140)"
}
flip() { python3 -I -c 'import sys; b=bytearray(open(sys.argv[1],"rb").read()); i=int(sys.argv[3]) % len(b); b[i]^=1; open(sys.argv[2],"wb").write(b)' "$@"; }
bundle_edit() { # in out offset-in-decompressed-body  (flip one byte of the bincode body, re-compress)
  local t; t=$(mktemp -d)
  head -c 12 "$1" >"$t/hdr"; tail -c +13 "$1" | zstd -dq >"$t/body"
  flip "$t/body" "$t/body2" "$3"; zstd -q -19 "$t/body2" -o "$t/body2.zst"
  cat "$t/hdr" "$t/body2.zst" >"$2"; rm -rf "$t"; }
copy_pub() { rm -rf "$2"; cp -r "$1" "$2"; }

# ---- shipped example proofs (EP, fast: verify only): every proof in examples/proofs.tsv verifies, against the
# example's own Challenge, under the program id the README states.
EXAMPLES=$HERE/../examples
README_VK=$(grep -oE '^0x[0-9a-f]{64}$' "$HERE/../README.md" | head -1)
has_packages() { [[ -f $1 ]] && python3 -I -c 'import json,sys; sys.exit(not json.load(open(sys.argv[1])).get("packages"))' "$1"; }
# The shipped proofs are the default guest's: they are verified as such, without --checker, whichever guest
# PL_CHECKER selects for the other cases.
CK_EP=(${CK[@]+"${CK[@]}"}); CK=()
while IFS=$'\t' read -r -u 3 ex thm chal _ _; do
  [[ -z $ex || $ex == \#* ]] && continue
  want "EP:$ex" fast || continue
  if has_packages "$EXAMPLES/$ex/lake-manifest.json" && [[ ! -d $EXAMPLES/$ex/.lake/packages ]]; then
    record "EP:$ex" ACCEPT SKIP "lake dependencies not fetched (run \`lake exe cache get\` in examples/$ex)"; continue; fi
  verify_case "EP:$ex" ACCEPT "$EXAMPLES/$ex/proof/public" "$EXAMPLES/$ex" "$chal" "$thm" "$README_VK"
done 3<"$EXAMPLES/proofs.tsv"
CK=(${CK_EP[@]+"${CK_EP[@]}"})

if [[ $TIER == slow || $TIER == all ]] && [[ P1 =~ $ONLY || N1 =~ $ONLY || . == "$ONLY" ]]; then
  VK=$("$PL" vkey ${CK[@]+"${CK[@]}"} | grep -oE '0x[0-9a-f]{64}' | head -1)
  echo "vkey: $VK" | tee -a "$RESULTS"
  rc=$(prove_full S-P1 "$T1" $A1 MyProof.lean); record S-P1prove 0 "$rc" "$(grep -E 'Maximum resident|Elapsed' "$W/S-P1/stderr" | tr -s ' ' | tr '\n' ' ')"
  P=$W/S-P1/out/public
  verify_case S-P1 ACCEPT "$P" "$T1" Challenge.lean $A1 "$VK"
  ls "$P" | tr '\n' ' ' | grep -qxE 'bundle.bin committed.bin proof.bin statement.json ?' && obs=clean || obs="$(ls "$P" | tr '\n' ' ')"
  record X2:files clean "$obs"
  grep -lE "$PRIVATE_RE" "$P"/* >/dev/null 2>&1 && record X2:names clean LEAK || record X2:names clean clean
  leak_check S-P1 "$W/S-P1"
  # Each whitelist COMPRESS prove costs ~4-8 min and 16-25 GB: T2 only on request (SLOW_T2=1).
  if [[ ${SLOW_T2:-0} == 1 ]]; then
    rc=$(prove_full S-P2 "$T2" $A2 MyProof.lean); record S-P2prove 0 "$rc"
    verify_case S-P2 ACCEPT "$W/S-P2/out/public" "$T2" Challenge.lean $A2 "$VK"
    N17B_SRC=$W/S-P2/out/public/committed.bin
  else N17B_SRC=$W/S-P4/out/public/committed.bin; fi
  # P6: statement.json is not read for the decision
  copy_pub "$P" "$W/P6"; sed -i 's/Foo.my_add_comm/Bar.sumList_reverse/' "$W/P6/statement.json"
  verify_case P6 ACCEPT "$W/P6" "$T1" Challenge.lean $A1 "$VK"
  # N17 committed bytes / N18 proof bytes
  copy_pub "$P" "$W/N17a"; flip "$P/committed.bin" "$W/N17a/committed.bin" 40
  verify_case N17a "V4|V5" "$W/N17a" "$T1" Challenge.lean $A1 "$VK"
  for off in 0 100000 -1; do
    copy_pub "$P" "$W/N18-$off"; flip "$P/proof.bin" "$W/N18-$off/proof.bin" "$off"
    verify_case "N18:$off" V4 "$W/N18-$off" "$T1" Challenge.lean $A1 "$VK"
  done
  # N19 vkey; N20 bundle root / membership (offsets in the bincode body, see MATRIX.md)
  verify_case N19a V3 "$P" "$T1" Challenge.lean $A1 "0x$(printf '11%.0s' {1..32})"
  # N26: the proof verified as the other guest. With that guest's id the bundle names another
  # program (V3). With the proof's own id, --vkey and --checker name different guests (exit 1).
  OTHER=both; [[ ${PL_CHECKER:-nanoda} == both ]] && OTHER=nanoda
  OVK=$("$PL" vkey --checker "$OTHER" | grep -oE '0x[0-9a-f]{64}' | head -1)
  CK_OWN=(${CK[@]+"${CK[@]}"}); CK=(--checker "$OTHER")
  verify_case N26a V3 "$P" "$T1" Challenge.lean $A1 "$OVK"
  grep -q "this build's \`--checker ${PL_CHECKER:-nanoda}\` guest" "$W/N26a/vstderr" && obs=named || obs=unnamed
  record N26a:names named "$obs"
  mkdir -p "$W/N26b"
  (cd "$T1" && "$PL" verify "${CK[@]}" "$P" --challenge Challenge.lean --theorem $A1 --project "$T1" --vkey "$VK") \
     >"$W/N26b/vstdout" 2>"$W/N26b/vstderr"; rc=$?
  if [[ $rc == 1 ]] && grep -q -- '--vkey and --checker disagree' "$W/N26b/vstderr"; then obs=ARGS; else obs="rc=$rc"; fi
  record N26b ARGS "$obs" "$(tail -1 "$W/N26b/vstderr" | cut -c1-140)"
  CK=(${CK_OWN[@]+"${CK_OWN[@]}"})
  copy_pub "$P" "$W/N19b"; bundle_edit "$P/bundle.bin" "$W/N19b/bundle.bin" 8
  verify_case N19b V3 "$W/N19b" "$T1" Challenge.lean $A1 "$VK"
  copy_pub "$P" "$W/N20a"; bundle_edit "$P/bundle.bin" "$W/N20a/bundle.bin" 88
  verify_case N20a "V3|V4" "$W/N20a" "$T1" Challenge.lean $A1 "$VK"
  copy_pub "$P" "$W/N20b"; bundle_edit "$P/bundle.bin" "$W/N20b/bundle.bin" 204
  verify_case N20b "V3|V4" "$W/N20b" "$T1" Challenge.lean $A1 "$VK"
  # N21 replay against other Challenges
  verify_case N21a V5 "$P" "$T2" Challenge.lean $A2 "$VK"
  verify_case N21b V5 "$P" "$T1" ChallengeAlt.lean $A1 "$VK"
  verify_case N21c "V5|ERR" "$P" "$T1" Challenge.lean Foo.my_add_comm_wrong "$VK"   # wrong --theorem
  # P4 salt: a second proof of T1
  rc=$(prove_full S-P4 "$T1" $A1 MyProof.lean); record S-P4prove 0 "$rc"
  cmp -s "$P/committed.bin" "$W/S-P4/out/public/committed.bin" && obs=same || obs=differ; record P4:committed same "$obs"
  cmp -s "$P/proof.bin" "$W/S-P4/out/public/proof.bin" && obs=same || obs=differ; record P4:proof differ "$obs"
  # N17b: committed bytes of another valid proof with the last byte flipped (S-P2; without SLOW_T2, S-P4,
  # a second proof of the same statement)
  copy_pub "$P" "$W/N17b"; python3 -I -c 'import sys; b=bytearray(open(sys.argv[1],"rb").read()); b[-1]^=0xff; open(sys.argv[2],"wb").write(b)' "$N17B_SRC" "$W/N17b/committed.bin"
  verify_case N17b "V4|V5" "$W/N17b" "$T1" Challenge.lean $A1 "$VK"
  # N24: a failed check yields no verifiable proof (full prove, precheck skipped)
  d=$W/N24; rm -rf "$d"; mkdir -p "$d"; mem_gate
  (cd "$T1" && "$PL" prove ${CK[@]+"${CK[@]}"} "$T1/NegSorryHelper.lean" --theorem $A1 --challenge Challenge.lean --project "$T1" \
     --out "$d/out" --skip-precheck ${PL_PROVE_ARGS:-}) >"$d/stdout" 2>"$d/stderr"; rc=$?
  [[ $rc != 0 && ! -e $d/out/public/proof.bin ]] && obs=NOPROOF || obs=PROOF
  record N24 NOPROOF "$obs" "rc=$rc"
  # K: a finished proof is kept until it is released. PICO_LEAN_RELEASE_FAILS (a `test-faults`
  # build) makes the release fail once the proof exists and has passed its checks.
  # K1: the error says that the proof is kept and where, and public/ holds nothing. The same
  # command again releases the kept proof without proving, and the result verifies.
  kprove() { # <case dir> <project> <proof file>: `prove` into <case dir>/out
    local d=$1 p=$2 f=$3; mem_gate
    (cd "$p" && "$PL" prove ${CK[@]+"${CK[@]}"} "$p/$f" --theorem $A1 --challenge Challenge.lean --project "$p" \
       --out "$d/out" ${PL_PROVE_ARGS:-}); }
  d=$W/K1; rm -rf "$d"; mkdir -p "$d"
  PICO_LEAN_RELEASE_FAILS=1 kprove "$d" "$T1" MyProof.lean >"$d/stdout" 2>"$d/stderr"; rc=$?
  if [[ $rc == 1 && -s $d/out/private/release/proof.bin && -z $(ls -A "$d/out/public") ]] \
      && grep -q 'The proof itself was made, and is kept in .*/private/release (private). Once the cause is removed, the same command, run again, releases it without proving again' "$d/stderr"; then obs=KEPT; else obs=ERR; fi
  record K1:kept KEPT "$obs" "rc=$rc $(grep -E '^error' "$d/stderr" | tail -1 | cut -c1-100)"
  rm -rf "$W/K-kept"; cp -r "$d/out" "$W/K-kept"   # the same kept proof, for K2 and K3
  kprove "$d" "$T1" MyProof.lean >"$d/stdout2" 2>"$d/stderr2"; rc=$?
  if [[ $rc == 0 && ! -e $d/out/private/release ]] && ! grep -q '^keygen' "$d/stderr2" \
      && grep -q '^kept proof: a proof of this statement made by an earlier run is in .*; it verifies and is released without proving again' "$d/stderr2"; then obs=RELEASED; else obs=ERR; fi
  record K1:again RELEASED "$obs" "rc=$rc"
  verify_case K1 ACCEPT "$d/out/public" "$T1" Challenge.lean $A1 "$VK"
  # K2: a kept proof with a byte changed is not released. It is removed, and the proof is made
  # again.
  d=$W/K2; rm -rf "$d"; mkdir -p "$d"; cp -r "$W/K-kept" "$d/out"
  flip "$d/out/private/release/proof.bin" "$d/changed" 100000; mv "$d/changed" "$d/out/private/release/proof.bin"
  kprove "$d" "$T1" MyProof.lean >"$d/stdout" 2>"$d/stderr"; rc=$?
  if [[ $rc == 0 && ! -e $d/out/private/release ]] && grep -q '^keygen' "$d/stderr" \
      && grep -q '^kept proof: what an earlier run kept in .* does not verify .*; it is removed and the proof is made again' "$d/stderr"; then obs=PROVED; else obs=ERR; fi
  record K2 PROVED "$obs" "rc=$rc"
  verify_case K2:verify ACCEPT "$d/out/public" "$T1" Challenge.lean $A1 "$VK"
  # K3: the theorem's statement was changed under the same name since the proof was kept: the
  # kept proof is for another statement, is removed, and the new statement is proved.
  d=$W/K3; rm -rf "$d"; mkdir -p "$d/proj"; cp -r "$W/K-kept" "$d/out"
  cp "$T1/lean-toolchain" "$d/proj/"; cp "$T1/ChallengeAlt.lean" "$d/proj/Challenge.lean"
  sed 's/^roots = .*/roots = ["MyProof", "Challenge"]/; /^  *"/d' "$T1/lakefile.toml" >"$d/proj/lakefile.toml"
  printf 'namespace Foo\n\ntheorem my_add_comm (a b : Nat) : a * b = b * a := Nat.mul_comm a b\n\nend Foo\n' >"$d/proj/MyProof.lean"
  kprove "$d" "$d/proj" MyProof.lean >"$d/stdout" 2>"$d/stderr"; rc=$?
  if [[ $rc == 0 && ! -e $d/out/private/release ]] && grep -q '^keygen' "$d/stderr" \
      && grep -q '^kept proof: what an earlier run kept in .* is for another statement; it is removed and the proof is made again' "$d/stderr"; then obs=PROVED; else obs=ERR; fi
  record K3 PROVED "$obs" "rc=$rc"
  verify_case K3:verify ACCEPT "$d/out/public" "$d/proj" Challenge.lean $A1 "$VK"
  verify_case K3:old V5 "$d/out/public" "$T1" Challenge.lean $A1 "$VK"
fi

echo "---- $(grep -c ' GAP ' "$RESULTS") gap, $(grep -c ' PASS ' "$RESULTS") pass, $(grep -c ' FAIL ' "$RESULTS") fail, $(grep -c ' BLOCKER ' "$RESULTS") blocker, $(grep -c ' SKIP ' "$RESULTS") skip  ($RESULTS)"
[[ $FAILS == 0 ]]
