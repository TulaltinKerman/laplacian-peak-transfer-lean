#!/usr/bin/env bash
set -euo pipefail
work=$(cd "$(dirname "$0")" && pwd)
mathlib=${1:?supply path to Mathlib v4.34.1 checkout with cached imports}
cd "$mathlib"
for f in SplitArithmetic SpectralCertificate TransportCertificate RampCertificate ResolventCurrent GraphTransport GraphLayers LayerEnergy ResolventCubic ChebyshevWindow PolynomialTail HeatWindow HeatResolvent SpectralGraphBound GraphSpectralData GraphSpectralInverse GraphSpectralHeat GraphJointSupport GraphLatticeBound GraphLatticeAsymptotic GraphPeakPhase GraphSupportArithmetic RationalMomentTrace GraphEvolution GraphEdgeCorollary; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$work" "$f" | tee "$work/$f.log"
  if grep -E 'sorryAx|error:|error\(' "$work/$f.log"; then exit 1; fi
done
cat "$work"/*.log | grep 'depends on axioms' | sort | uniq -c
