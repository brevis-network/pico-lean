#!/usr/bin/env bash
# Full native nanoda check of every export (nothing trusted, whitelist = propext, Classical.choice,
# Quot.sound). Not a pico-lean layer: a baseline showing what the bare checker says about each
# fixture, so a guest/precheck result can be told apart from a malformed fixture.
# Usage: nanoda_baseline.sh <nanoda_bin> <exports-dir> [glob]   → prints "name<TAB>exit<TAB>last line"
set -uo pipefail
ulimit -c 0   # negative cases panic; never leave core dumps
BIN=${1:?nanoda_bin}; D=${2:?exports dir}; G=${3:-*.ndjson}
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
for f in "$D"/$G; do
  n=$(basename "$f" .ndjson)
  printf '{"export_file_path":"%s","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true,"print_success_message":true}\n' "$f" >"$TMP/cfg.json"
  timeout 600 "$BIN" "$TMP/cfg.json" >"$TMP/out" 2>&1; rc=$?
  printf '%s\t%s\t%s\n' "$n" "$rc" "$(grep -v '^\s*$' "$TMP/out" | grep -v 'run with' | tail -1 | cut -c1-160)"
done
