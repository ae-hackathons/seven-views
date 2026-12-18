#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the prebuilt Mathlib and dependency directories}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for module in Renyi Parity Bounds MomentAudit Factors PowerSums BinaryForms Balance SevenProof; do
  echo "Checking $module.lean"
  lean -o "$build/$module.olean" "$module.lean"
done
