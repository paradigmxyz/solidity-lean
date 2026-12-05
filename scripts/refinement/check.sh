#!/usr/bin/env bash
# Check the refinement of solar's bytecode against SolidCore.
#
# Builds solar at the commit in scripts/refinement/solar-rev, regenerates the
# corpus's bytecode and source files and fails if any differs from the checked-in
# copy, then does the same for solar's analysis facts on the corpus with
# scripts/refinement/facts.sh (solar at scripts/refinement/prove-rev). Finally it
# builds SolidCore.Refinement, which checks every refinement proof, and
# SolidCore.Refinement.Facts, which checks every fact's Lean theorem.
# LAKE_BUILD_FLAGS (default none) go to both builds, such as -KleanMemory=7000: the memory cap is
# part of each root module's trace (lakefile.lean), so a build under the cap the modules were
# built with reuses them. Both builds reconfigure (-R), so the cap is the one given here, not the
# one in Lake's saved configuration.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."

scripts/refinement/gen.sh --check
scripts/refinement/facts.sh --check
lake exe cache get
lake -R build ${LAKE_BUILD_FLAGS:-} SolidCore.Refinement
lake -R build ${LAKE_BUILD_FLAGS:-} SolidCore.Refinement.Facts
