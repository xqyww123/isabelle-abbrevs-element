#!/usr/bin/env bash
set -euo pipefail
"$ISABELLE" build -b "$@" -d tests $(grep -v '^[[:space:]]*#' tools/required_sessions.txt)
