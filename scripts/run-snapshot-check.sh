#!/usr/bin/env bash
set -euo pipefail

# heaptrack_print backend-es/test-snapshots/heaptrack.pbo.1776666783.gz.zst --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SNAP_DIR="$ROOT/backend-es/test-snapshots"
LEAN_OUT_DIR="${LEAN_OUT_DIR:-output-es-lean}"
LEAN_BIN="$ROOT/.lake/build/bin/purescript-backend-optimizer"

# --- Configuration ---
MAX_MEM_GB=8
TIMEOUT_SEC=180
USE_HEAPTRACK=false
SNAPSHOT_PATTERNS=()
# ---------------------

# --- Argument Parsing ---
while [[ $# -gt 0 ]]; do
    case "$1" in
        --profile)
            USE_HEAPTRACK=true
            shift
            ;;
        *)
            SNAPSHOT_PATTERNS+=("$1")
            shift
            ;;
    esac
done

# Global variable to store peak memory across function calls
PEAK_MEM_MB=0

run_with_timeout_and_memoryleak_detection() {
    local max_mem_gb=$1
    local timeout_sec=$2
    shift 2
    local cmd=("$@")

    local heap_file=""
    if [ "$USE_HEAPTRACK" = true ]; then
        # FIX: Define the timestamp ONCE so the filename matches later
        local ts=$(date +%s)
        heap_file="heaptrack.pbo.$ts.gz"
        echo "Profiling enabled. Output base: $heap_file"
        cmd=("heaptrack" "-o" "$heap_file" "${cmd[@]}")
    fi

    local max_mem_kb=$((max_mem_gb * 1024 * 1024))
    local start_ts=$(date +%s)

    set -m
    "${cmd[@]}" &
    local pid=$!
    set +m

    local peak_kb=0
    local killed_by_monitor=0

    while kill -0 "$pid" 2>/dev/null; do
        local children
        children=$(pgrep -P "$pid" || echo "")
        local pids_to_check="$pid $children"

        local current_mem=0
        # Sum RSS for the whole tree
        current_mem=$(ps -o rss= -p $pids_to_check 2>/dev/null | awk '{sum+=$1} END {print sum+0}')

        local now=$(date +%s)
        local elapsed=$((now - start_ts))

        [[ "$current_mem" -gt "$peak_kb" ]] && peak_kb=$current_mem

        if [ "$current_mem" -gt "$max_mem_kb" ]; then
            echo -e "\nERROR: Memory limit exceeded (${max_mem_gb}GB). Killing process tree..." >&2
            kill -9 -"$pid" 2>/dev/null || kill -9 "$pid" 2>/dev/null
            killed_by_monitor=137
            break
        fi

        if [ "$elapsed" -gt "$timeout_sec" ]; then
            echo -e "\nERROR: Timeout reached (${timeout_sec}s). Killing process tree..." >&2
            kill -9 -"$pid" 2>/dev/null || kill -9 "$pid" 2>/dev/null
            killed_by_monitor=124
            break
        fi
        sleep 1
    done

    wait "$pid" 2>/dev/null || true
    PEAK_MEM_MB=$((peak_kb / 1024))

    # --- Print Report Info ---
    if [ "$USE_HEAPTRACK" = true ]; then
        # Check for exact file or the one with .zst (heaptrack often adds this)
        local found_file=""
        if [ -f "$heap_file" ]; then found_file="$heap_file";
        elif [ -f "$heap_file.zst" ]; then found_file="$heap_file.zst";
        fi

        if [ -n "$found_file" ]; then
            echo -e "\n[PROFILER] Heaptrack report saved to: $SNAP_DIR/$found_file"
            echo "[PROFILER] Analyze with: heaptrack --analyze $SNAP_DIR/$found_file"
        else
            echo -e "\n[PROFILER] Warning: Heaptrack file $heap_file not found."
        fi
    fi

    return ${killed_by_monitor:-0}
}

# Ensure clean state
rm -rf "$LEAN_OUT_DIR"

echo "1. Building Lean Optimizer..."
lake build purescript-backend-optimizer

echo "2. Building PureScript snapshots (CoreFn generation)..."
cd "$SNAP_DIR"
spago build

echo "Build complete. Ready to run tests."

echo "Running $LEAN_BIN..."

# Disable exit on error temporarily to handle the monitor's return codes
set +e
start_time=$(date +%s)
run_with_timeout_and_memoryleak_detection \
    "$MAX_MEM_GB" \
    "$TIMEOUT_SEC" \
    "$LEAN_BIN" build --corefn-dir=output --output-dir="$LEAN_OUT_DIR"
RC=$?
end_time=$(date +%s)
set -e

ELAPSED=$((end_time - start_time))

# Evaluate the result
if [ "$RC" -eq 137 ]; then
    echo "FAILED: Process killed due to memory leak (> ${MAX_MEM_GB}GB). Peak: ${PEAK_MEM_MB}MB" >&2
    # We exit after the snapshots logic to allow seeing what failed
    exit 137
elif [ "$RC" -eq 124 ]; then
    echo "FAILED: Process timed out. Peak: ${PEAK_MEM_MB}MB" >&2
    exit 124
fi

if [ "$RC" -ne 0 ] && [ "$RC" -ne 137 ] && [ "$RC" -ne 124 ]; then
    echo "FAILED: Process exited with code $RC." >&2
    exit "$RC"
fi


echo "Build successful in ${ELAPSED}s (Peak Memory: ${PEAK_MEM_MB}MB)"

# --- Snapshot Comparison ---
status=0
matched=0

while IFS= read -r snapshot; do
    name="$(basename "$snapshot" .js)"

    # Filter snapshots if arguments were provided (now stored in SNAPSHOT_PATTERNS)
    if [ "${#SNAPSHOT_PATTERNS[@]}" -gt 0 ]; then
        keep=0
        for pattern in "${SNAPSHOT_PATTERNS[@]}"; do
            [[ "$name" == "$pattern"* ]] && keep=1
        done
        [[ $keep -eq 0 ]] && continue
    fi

    matched=$((matched + 1))
    actual="$LEAN_OUT_DIR/$name/index.js"

    if [ ! -f "$actual" ]; then
        printf 'MISSING %s\n' "$name"
        status=1
        continue
    fi

    if diff -u "$snapshot" "$actual" > /tmp/pbo-snapshot-diff.txt; then
        printf 'OK %s\n' "$name"
    else
        printf 'DIFF %s\n' "$name"
        sed -n '1,120p' /tmp/pbo-snapshot-diff.txt
        status=1
    fi
done < <(find snapshots-out -name 'Snapshot.*.js' | sort)

if [ "$matched" -eq 0 ]; then
    printf 'No snapshots matched.\n' >&2
    exit 2
fi

exit "$status"
