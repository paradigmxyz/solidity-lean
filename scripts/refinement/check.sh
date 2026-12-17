#!/usr/bin/env bash
# Check the refinement of solar's bytecode against SolidCore.
#
# Builds solar at the commit in scripts/refinement/solar-rev, regenerates the
# corpus's bytecode and source files and fails if any differs from the checked-in
# copy, then does the same for solar's analysis facts on the corpus with
# scripts/refinement/facts.sh (solar at scripts/refinement/prove-rev). It then
# builds SolidCore.Refinement, which checks every refinement proof, and
# SolidCore.Refinement.Facts, which checks every fact's Lean theorem.
# It also builds the separate source-profile compiler and runs its driver tests.
# LAKE_BUILD_FLAGS (default none) go to all builds, such as -KleanMemory=7000: the memory cap is
# part of each root module's trace (lakefile.lean), so a build under the cap the modules were
# built with reuses them. All builds reconfigure (-R), so the cap is the one given here, not the
# one in Lake's saved configuration.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."

scripts/refinement/gen.sh --check
scripts/refinement/facts.sh --check
lake exe cache get
lake -R build ${LAKE_BUILD_FLAGS:-} SolidCore.Refinement
lake -R build ${LAKE_BUILD_FLAGS:-} SolidCore.Refinement.Facts

# Keep source-profile compilation and its axiom audit separate from
# the refinement statements above. Exercise the driver on the actual
# compiled library, including fresh pins for incorrect images.
lake -R build ${LAKE_BUILD_FLAGS:-} VerifiedCompiler
python3 -I tests/verified/test_driver.py
