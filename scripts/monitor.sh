#!/usr/bin/env bash
# Notice we removed `-e` here so the loop doesn't crash on minor command failures
set -uo pipefail

MAX_MEM_GB=4
TIMEOUT_SEC=180
USE_HEAPTRACK=false
CMD=()

while [[ $# -gt 0 ]]; do
    case "$1" in
        -m|--mem) MAX_MEM_GB="$2"; shift 2 ;;
        -t|--timeout) TIMEOUT_SEC="$2"; shift 2 ;;
        -p|--profile) USE_HEAPTRACK=true; shift ;;
        --) shift; CMD=("$@"); break ;;
        *) echo "Unknown option: $1"; exit 1 ;;
    esac
done

if [ ${#CMD[@]} -eq 0 ]; then
    echo "Usage: $0 [-m GB] [-t SEC] [--profile] -- <command>"
    exit 1
fi

PEAK_MEM_MB=0
MAX_MEM_KB=$((MAX_MEM_GB * 1024 * 1024))
START_TS=$(date +%s)
HEAP_FILE=""

if [ "$USE_HEAPTRACK" = true ]; then
    ts=$(date +%s)
    HEAP_FILE="heaptrack.monitor.$ts.gz"
    echo "[MONITOR] Profiler active. Output will be: $HEAP_FILE"
    CMD=("heaptrack" "-o" "$HEAP_FILE" "${CMD[@]}")
fi

# Start the process in its own process group
set -m
"${CMD[@]}" &
PID=$!
set +m

# TRAP: If the monitor script exits, errors, or gets Ctrl+C, clean up orphans!
cleanup() {
    if kill -0 "$PID" 2>/dev/null; then
        kill -9 -"$PID" 2>/dev/null || kill -9 "$PID" 2>/dev/null || true
    fi
}
trap cleanup EXIT INT TERM

KILLED_BY_MONITOR=0

while kill -0 "$PID" 2>/dev/null; do
    # Safely get children and RSS memory without triggering script exit on failure
    CHILDREN=$(pgrep -P "$PID" | tr '\n' ' ' || true)

    # We run ps and awk. If ps fails (e.g. process just died), awk will output 0.
    CURRENT_MEM=$(ps -o rss= -p $PID $CHILDREN 2>/dev/null | awk '{sum+=$1} END {print sum+0}' || echo "0")

    # Failsafe: Ensure it's a valid integer
    if [[ ! "$CURRENT_MEM" =~ ^[0-9]+$ ]]; then
        CURRENT_MEM=0
    fi

    [[ "$CURRENT_MEM" -gt "$((PEAK_MEM_MB * 1024))" ]] && PEAK_MEM_MB=$((CURRENT_MEM / 1024))

    # 1. Check Memory limit
    if [ "$CURRENT_MEM" -gt "$MAX_MEM_KB" ]; then
        echo -e "\n[MONITOR] Memory Limit Exceeded (${MAX_MEM_GB}GB). Killing process..." >&2
        kill -9 -"$PID" 2>/dev/null || kill -9 "$PID" 2>/dev/null || true
        KILLED_BY_MONITOR=137
        break
    fi

    # 2. Check Timeout limit
    NOW=$(date +%s)
    if [ $((NOW - START_TS)) -gt "$TIMEOUT_SEC" ]; then
        echo -e "\n[MONITOR] Timeout Reached (${TIMEOUT_SEC}s). Killing process..." >&2
        kill -9 -"$PID" 2>/dev/null || kill -9 "$PID" 2>/dev/null || true
        KILLED_BY_MONITOR=124
        break
    fi
    sleep 1
done

# Wait for the main background task to finish and get its exit code
wait "$PID" 2>/dev/null || EXIT_CODE=$?
EXIT_CODE=${KILLED_BY_MONITOR:-${EXIT_CODE:-0}}

echo "[MONITOR] Execution finished. Peak Memory: ${PEAK_MEM_MB}MB. Exit Code: $EXIT_CODE"

if [ "$USE_HEAPTRACK" = true ]; then
    # Heaptrack usually appends .zst for zstd compression
    [[ -f "$HEAP_FILE.zst" ]] && HEAP_FILE="$HEAP_FILE.zst"
    if [ -f "$HEAP_FILE" ]; then
        echo "[MONITOR] Heaptrack file saved: $PWD/$HEAP_FILE"
        echo "[MONITOR] Analyze in GUI with: heaptrack --analyze $PWD/$HEAP_FILE"
        echo "[MONITOR] or for AI with: heaptrack_print $PWD/$HEAP_FILE --print-peaks --print-allocators --merge-backtraces=1 --shorten-templates=1 | head -1000"
    else
        echo "[MONITOR] Warning: Expected heaptrack file not found ($HEAP_FILE)"
    fi
fi

# Remove the trap so we don't accidentally kill other things on natural exit,
# then exit with the actual status code
trap - EXIT INT TERM
exit "$EXIT_CODE"
