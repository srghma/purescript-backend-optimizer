#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SNAP_DIR="$ROOT/backend-es/test-snapshots"
LEAN_OUT_DIR="${LEAN_OUT_DIR:-output-es-lean}"
LEAN_BIN="$ROOT/.lake/build/bin/purescript-backend-optimizer"

cd "$SNAP_DIR"

spago build

echo "spago build finished. Running $LEAN_BIN build --corefn-dir=output --output-dir=$LEAN_OUT_DIR"

# Sometimes `bash scripts/run-snapshot-check.sh XXX` has infinite loading problem on
#
# ```
# [254/438] Data.Some.Some
# ^C
# ```
#
# I have added timeout

start_ts="$(date +%s)"

set +e
timeout 180s "$LEAN_BIN" build --corefn-dir=output --output-dir="$LEAN_OUT_DIR"
rc=$?
set -e

end_ts="$(date +%s)"
elapsed=$((end_ts - start_ts))

if [ "$rc" -eq 124 ]; then
  echo "ERROR: build timed out after 180 seconds" >&2
  exit 124
elif [ "$rc" -ne 0 ]; then
  echo "ERROR: build failed with exit code $rc (after ${elapsed}s)" >&2
  exit "$rc"
else
  echo "build finished successfully in ${elapsed}s"
fi

status=0
matched=0

while IFS= read -r snapshot; do
  name="$(basename "$snapshot" .js)"

  if [ "$#" -gt 0 ]; then
    keep=0
    for pattern in "$@"; do
      case "$name" in
        "$pattern"*) keep=1 ;;
      esac
    done
    if [ "$keep" -ne 1 ]; then
      continue
    fi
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
