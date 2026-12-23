#!/usr/bin/env bash
# Benchmark one pico-lean sample, phase by phase. Run it on the machine that proves.
#
#   run.sh --bin <pico-lean> --file F.lean --challenge C.lean --theorem T [--project P] \
#          [--verifier-challenge HEX32] [--checker nanoda|both] [--elf ELF] [--vkey ID] \
#          [--public-module M]... [--gpu N] [--skip-prove] [--out DIR] [--interval 30]
#
# Without --verifier-challenge a random one is drawn and passed to prove and verify alike.
#
# Two runs of `pico-lean prove`: (1) --execute-only for precheck + guest execute, (2) the full
# prove to COMPRESS; then `pico-lean verify`. Phase times come from timestamps on the CLI's own
# stderr markers, so they include whatever the CLI does between two markers.
# Timing taken while the host is loaded is "contended"; summary.md prints the load beside every number.
set -uo pipefail

BIN=pico-lean FILE= CHALLENGE= THEOREM= PROJECT= GPU= SKIP_PROVE=0 OUT= INTERVAL=30 VC= ELF= VKEY= CHECKER=
PUBMODS=()
while [ $# -gt 0 ]; do
  case $1 in
    --bin) BIN=$2; shift 2;; --file) FILE=$2; shift 2;; --challenge) CHALLENGE=$2; shift 2;;
    --theorem) THEOREM=$2; shift 2;; --project) PROJECT=$2; shift 2;; --gpu) GPU=$2; shift 2;;
    --skip-prove) SKIP_PROVE=1; shift;; --out) OUT=$2; shift 2;; --interval) INTERVAL=$2; shift 2;;
    --verifier-challenge) VC=$2; shift 2;; --elf) ELF=$2; shift 2;; --vkey) VKEY=$2; shift 2;;
    --public-module) PUBMODS+=(--public-module "$2"); shift 2;;
    --checker) CHECKER=$2; shift 2;;
    *) echo "unknown arg $1" >&2; exit 2;;
  esac
done
[ -n "$FILE" ] && [ -n "$CHALLENGE" ] && [ -n "$THEOREM" ] || { echo "need --file --challenge --theorem" >&2; exit 2; }
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-bench-out/$(basename "$FILE" .lean)-$(date +%Y%m%d-%H%M%S)}
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
VC=${VC:-0x$(od -An -tx1 -N32 /dev/urandom | tr -d ' \n')}
# arguments shared by prove and verify: project, public modules, verifier challenge
PARGS=(); [ -n "$PROJECT" ] && PARGS=(--project "$PROJECT")
PARGS+=("${PUBMODS[@]}" --verifier-challenge "$VC")
# the guest: --checker goes to prove and verify alike
[ -n "$CHECKER" ] && PARGS+=(--checker "$CHECKER")
ELFARG=(); [ -n "$ELF" ] && ELFARG=(--elf "$ELF")
echo "$VC" > "$OUT/verifier-challenge.txt"
GPUARG=(); CUDA_ENV=()
if [ -n "$GPU" ]; then GPUARG=(--gpu); CUDA_ENV=(env "CUDA_VISIBLE_DEVICES=$GPU"); fi
R=$OUT/result.env; : > "$R"
now() { date +%s.%N; }
kv() { echo "$1=$2" >> "$R"; echo "$1=$2"; }
dur() { awk -v a="$1" -v b="$2" 'BEGIN{printf "%.1f", b-a}'; }

# timestamp every stderr line (and echo it) so phases can be cut at the CLI's markers
stamp() { while IFS= read -r l; do printf '%s\t%s\n' "$(date +%s.%N)" "$l"; done; }
marker() { # file, regex -> epoch of first match or empty
  awk -F'\t' -v re="$2" '$2 ~ re {print $1; exit}' "$1"; }
# /usr/bin/time -v field
tfield() { sed -n "s/^[[:space:]]*$2: //p" "$1" | head -1; }
rss_gib() { awk -v k="$1" 'BEGIN{printf "%.2f", k/1048576}'; }
hms2s() { awk -F: '{ if (NF==3) print $1*3600+$2*60+$3; else print $1*60+$2 }'; }

# ---- host info
{
  echo "date: $(date -Is)"; echo "host: $(hostname)"
  echo "cpu: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //')"
  echo "cores: $(nproc)"; echo "mem: $(awk '/MemTotal/{printf "%.0f GiB", $2/1048576}' /proc/meminfo)"
  echo "kernel: $(uname -r)"; echo "bin: $(readlink -f "$(command -v "$BIN")" 2>/dev/null || echo "$BIN")"
  echo "bin_sha256: $(sha256sum "$(command -v "$BIN")" 2>/dev/null | cut -c1-16)"
  [ -n "$GPU" ] && nvidia-smi -i "$GPU" --query-gpu=name,memory.total,memory.used --format=csv,noheader
  echo "load_start: $(cut -d' ' -f1-3 /proc/loadavg)"
} > "$OUT/host.txt"
LOAD_START=$(cut -d' ' -f1-3 /proc/loadavg)

if [ -n "$GPU" ]; then # idle check before starting: the card must be free
  used=$(nvidia-smi -i "$GPU" --query-gpu=memory.used --format=csv,noheader,nounits | tr -d ' ')
  uuid=$(nvidia-smi --query-gpu=index,uuid --format=csv,noheader | awk -F', ' -v i="$GPU" '$1==i{print $2}')
  apps=$(nvidia-smi --query-compute-apps=gpu_uuid --format=csv,noheader | grep -c "$uuid" || true)
  if [ "$used" -ge 1024 ] || [ "$apps" -gt 0 ]; then echo "GPU $GPU is busy (used=${used}MiB apps=$apps); aborting" >&2; exit 3; fi
fi

python3 -I "$HERE/sampler.py" $$ "$INTERVAL" "$OUT/load.tsv" "$GPU" &
SAMPLER=$!
trap 'kill $SAMPLER 2>/dev/null; wait $SAMPLER 2>/dev/null' EXIT

# ---- 1. precheck + guest execute (no proof)
EO=$OUT/execute-only
mkdir -p "$EO"
T0=$(now)
/usr/bin/time -v -o "$OUT/time-execute.txt" \
  "$BIN" prove "$FILE" --theorem "$THEOREM" --challenge "$CHALLENGE" "${PARGS[@]}" "${ELFARG[@]}" --out "$EO" --execute-only \
  > "$OUT/execute.stdout" 2> >(stamp > "$OUT/execute.stderr.ts")
EXEC_RC=$?
sleep 0.3 # let the stamping subshell flush
T1=$(now)
kv execute_rc $EXEC_RC
kv execute_total_s "$(dur "$T0" "$T1")"
P0=$(marker "$OUT/execute.stderr.ts" '^native precheck'); G0=$(marker "$OUT/execute.stderr.ts" '^executing the guest')
B0=$(marker "$OUT/execute.stderr.ts" '^building and exporting')
[ -n "$B0" ] && [ -n "$P0" ] && kv lake_export_s "$(dur "$B0" "$P0")"
[ -n "$P0" ] && [ -n "$G0" ] && kv native_precheck_s "$(dur "$P0" "$G0")"
[ -n "$G0" ] && kv guest_execute_s "$(dur "$G0" "$T1")"
kv execute_peak_rss_gib "$(rss_gib "$(tfield "$OUT/time-execute.txt" 'Maximum resident set size (kbytes)')")"
# cycles / chunks: only if the CLI or guest log prints them (else n/a, never guessed)
cyc=$(grep -rhoiE '[0-9]+ cycle\(s\)|cycles?[=: ]+[0-9]+' "$OUT/execute.stdout" "$OUT/execute.stderr.ts" "$EO/private/prove.log" 2>/dev/null | grep -oE '[0-9]+' | head -1)
chk=$(grep -rhoiE '[0-9]+ chunk\(s\)|chunks?[=: ]+[0-9]+' "$OUT/execute.stdout" "$OUT/execute.stderr.ts" "$EO/private/prove.log" 2>/dev/null | grep -oE '[0-9]+' | head -1)
kv guest_cycles "${cyc:-n/a}"; kv execute_chunks "${chk:-n/a}"

# ---- 2. full prove to COMPRESS
PV=$OUT/prove; PUB=$PV/public
if [ "$SKIP_PROVE" = 0 ] && [ "$EXEC_RC" = 0 ]; then
  mkdir -p "$PV"
  T0=$(now)
  /usr/bin/time -v -o "$OUT/time-prove.txt" "${CUDA_ENV[@]}" \
    "$BIN" prove "$FILE" --theorem "$THEOREM" --challenge "$CHALLENGE" "${PARGS[@]}" "${ELFARG[@]}" --out "$PV" "${GPUARG[@]}" \
    > "$OUT/prove.stdout" 2> >(stamp > "$OUT/prove.stderr.ts")
  PROVE_RC=$?
  sleep 0.3; T1=$(now)
  kv prove_rc $PROVE_RC; kv prove_total_s "$(dur "$T0" "$T1")"
  K0=$(marker "$OUT/prove.stderr.ts" '^keygen')
  [ -n "$K0" ] && kv keygen_prove_export_selfverify_s "$(dur "$K0" "$T1")"
  kv prove_peak_rss_gib "$(rss_gib "$(tfield "$OUT/time-prove.txt" 'Maximum resident set size (kbytes)')")"
  kv prove_mode "$([ -n "$GPU" ] && echo "gpu CUDA_VISIBLE_DEVICES=$GPU" || echo cpu)"
  # `prove` prints "proved: N chunk proof(s)" on stderr
  pchk=$(grep -rhoiE '[0-9]+ chunk proof\(s\)|[0-9]+ chunk\(s\)|chunks?[=: ]+[0-9]+' "$OUT/prove.stdout" "$OUT/prove.stderr.ts" "$PV/private/prove.log" 2>/dev/null | grep -oE '[0-9]+' | head -1)
  kv compress_chunks "${pchk:-n/a}"
  for f in proof.bin bundle.bin committed.bin; do
    [ -f "$PUB/$f" ] && kv "size_${f%.bin}_bytes" "$(stat -c %s "$PUB/$f")"
  done
  # ---- 3. verify (public dir only)
  if [ "$PROVE_RC" = 0 ]; then
    # Pin --vkey when given; otherwise take the id `prove` printed (only shows the run is self-consistent).
    VK=${VKEY:-$(sed -n 's/^vkey: //p' "$OUT/prove.stdout" | head -1)}
    T0=$(now)
    /usr/bin/time -v -o "$OUT/time-verify.txt" \
      "$BIN" verify "$PUB" --challenge "$CHALLENGE" --theorem "$THEOREM" "${PARGS[@]}" --vkey "$VK" \
      > "$OUT/verify.stdout" 2> "$OUT/verify.stderr"
    VRC=$?; T1=$(now)
    kv verify_rc $VRC; kv verify_total_s "$(dur "$T0" "$T1")"
    kv verify_peak_rss_gib "$(rss_gib "$(tfield "$OUT/time-verify.txt" 'Maximum resident set size (kbytes)')")"
  fi
fi

# ---- load summary
kill $SAMPLER 2>/dev/null; wait $SAMPLER 2>/dev/null; trap - EXIT
LOAD_END=$(cut -d' ' -f1-3 /proc/loadavg)
kv load_start "\"$LOAD_START\""; kv load_end "\"$LOAD_END\""
awk -F'\t' 'NR>1{n++; f+=$5; if($5>fm)fm=$5; l+=$2; if($2>lm)lm=$2; if($3>bm)bm=$3; if($9!="-"&&$9!="?"&&$9>gf)gf=$9}
  END{if(n) printf "load_samples=%d\nforeign_cores_mean=%.1f\nforeign_cores_max=%.1f\nload1_mean=%.1f\nload1_max=%.1f\ngpu_foreign_procs_max=%d\n",n,f/n,fm,l/n,lm,gf}' "$OUT/load.tsv" | tee -a "$R"
CORES=$(nproc)
FM=$(sed -n 's/^foreign_cores_mean=//p' "$R")
CONT=$(awk -v f="${FM:-0}" -v c="$CORES" 'BEGIN{print (f > 0.05*c) ? "CONTENDED" : "quiet"}')
kv timing_class "$CONT"

# ---- summary.md
g() { sed -n "s/^$1=//p" "$R" | head -1; }
{
  echo "# $(basename "$FILE") / $THEOREM ($(g prove_mode)) — $CONT"
  echo; echo "host: $(sed -n 's/^cpu: //p' "$OUT/host.txt"), $CORES cores, $(sed -n 's/^mem: //p' "$OUT/host.txt")"
  echo "load average (1/5/15) start: $(g load_start)  end: $(g load_end); sampled foreign CPU: mean $(g foreign_cores_mean) / max $(g foreign_cores_max) cores of $CORES"; echo
  echo "| phase | wall (s) | peak RSS (GiB) | note |"; echo "|---|---|---|---|"
  echo "| lake build + export | $(g lake_export_s) | | |"
  echo "| native precheck | $(g native_precheck_s) | | |"
  echo "| guest execute | $(g guest_execute_s) | $(g execute_peak_rss_gib) | cycles $(g guest_cycles), chunks $(g execute_chunks) |"
  echo "| prove to COMPRESS (keygen+prove+export+self-verify) | $(g keygen_prove_export_selfverify_s) | $(g prove_peak_rss_gib) | chunks $(g compress_chunks); whole command $(g prove_total_s) s incl. lake/precheck |"
  echo "| verify | $(g verify_total_s) | $(g verify_peak_rss_gib) | whole command incl. challenge export |"
  echo; echo "sizes (bytes): proof $(g size_proof_bytes), bundle $(g size_bundle_bytes), committed $(g size_committed_bytes)"
} > "$OUT/summary.md"
cat "$OUT/summary.md"
