#!/usr/bin/env bash
set -euo pipefail

# heaptrack_print backend-es/test-snapshots/heaptrack.pbo.1776666783.gz.zst --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SNAP_DIR="$ROOT/backend-es/test-snapshots"
MONITOR="$ROOT/scripts/monitor.sh"
LEAN_OUT_DIR="${LEAN_OUT_DIR:-output-es-lean}"
LEAN_BIN="$ROOT/.lake/build/bin/purescript-backend-optimizer"

# Config
MAX_MEM=4
TIMEOUT=180
USE_HEAPTRACK=false
SNAPSHOT_PATTERNS=()

while [[ $# -gt 0 ]]; do
    case "$1" in
        --profile) USE_HEAPTRACK=true; shift ;;
        *) SNAPSHOT_PATTERNS+=("$1"); shift ;;
    esac
done

# Build the Monitor arguments
MONITOR_ARGS=("-m" "$MAX_MEM" "-t" "$TIMEOUT")
if [ "$USE_HEAPTRACK" = true ]; then
    MONITOR_ARGS+=("--profile")
fi

echo "--- Building ---"
lake build purescript-backend-optimizer
cd "$SNAP_DIR"
spago build
rm -rf "$LEAN_OUT_DIR"

echo "--- Executing Optimizer ---"
# Temporarily disable set -e so we can handle monitor's exit code
set +e
"$MONITOR" "${MONITOR_ARGS[@]}" -- \
    "$LEAN_BIN" build --corefn-dir=output --output-dir="$LEAN_OUT_DIR"
RC=$?
set -e

if [ "$RC" -ne 0 ]; then
    echo "Optimizer failed with code $RC"
    [[ "$RC" -eq 137 ]] && exit 137
    [[ "$RC" -eq 124 ]] && exit 124
    exit "$RC"
fi

echo "--- Comparing Snapshots ---"
status=0
matched=0
while IFS= read -r snapshot; do
    name="$(basename "$snapshot" .js)"
    if [ "${#SNAPSHOT_PATTERNS[@]}" -gt 0 ]; then
        keep=0
        for p in "${SNAPSHOT_PATTERNS[@]}"; do [[ "$name" == "$p"* ]] && keep=1; done
        [[ $keep -eq 0 ]] && continue
    fi

    matched=$((matched + 1))
    actual="$LEAN_OUT_DIR/$name/index.js"

    if [ ! -f "$actual" ]; then
        printf 'MISSING %s\n' "$name"; status=1; continue
    fi

    if diff -u "$snapshot" "$actual" > /tmp/pbo-diff.txt; then
        printf 'OK %s\n' "$name"
    else
        printf 'DIFF %s\n' "$name"
        sed -n '1,50p' /tmp/pbo-diff.txt
        status=1
    fi
done < <(find snapshots-out -name 'Snapshot.*.js' | sort)

exit "$status"
