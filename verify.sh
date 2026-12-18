#!/bin/sh
# Offline check with Lean 4.19 and the prebuilt Mathlib paths on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
echo "Building in $build"
export LEAN_PATH="$build:${LEAN_PATH:?Set LEAN_PATH to the prebuilt Mathlib and dependency directories}"
for mod in Renyi Parity Connectivity Minors Atoms Masks Screen Sweep Linear Witnesses Decision Bridge PolygonData Polygon Chains Fourteen Bounds Cycle NineAtoms NineMasks NineScreen NineCheck NineReplay NineDecision NineGenerate NineWalk NineCoverage NineReduction NineGeometry NineResult
do
  echo "Checking $mod"
  lean -o "$build/$mod.olean" "./$mod.lean"
done
lean Smoke.lean
