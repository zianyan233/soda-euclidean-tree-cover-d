#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${LEAN_PATH:-}" ]; then
  exec lake env sh -c 'test -n "$LEAN_PATH" && exec sh verify.sh'
fi
lean --version
lean -j1 Key.lean
python3 -B stress.py
