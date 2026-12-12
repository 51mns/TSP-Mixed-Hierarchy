#!/bin/sh
set -eu

workspace="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
mathlib_dir="${TSP_MATHLIB_DIR:-$workspace/.build/mathlib424}"
lean_bin_dir="${TSP_LEAN_BIN_DIR:-$workspace/.build/lean424/lean-4.24.0-darwin_aarch64/bin}"
build_dir="${TSP_BUILD_DIR:-$workspace/.build/verified-424}"

export PATH="$lean_bin_dir:$PATH"
export LEAN_PATH="$build_dir:$mathlib_dir/.lake/build/lib/lean"
for pkg in "$mathlib_dir"/.lake/packages/*; do
  if [ -d "$pkg/.lake/build/lib/lean" ]; then
    LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
  fi
done

mkdir -p "$build_dir"
cd "$workspace"
lean --version
if [ "$#" -eq 0 ]; then
  set -- Gluing Hierarchy CriticalCuts CriticalHierarchy CycleQuotient DegreeParity \
    SelectedConnectivity RootDistribution RecursiveGluing CycleTransfer PortInvariant \
    K5Data K5Certificate K5RationalProjection \
    CostBridge HeldKarp \
    LocalTransfer GraphTransfer NodeTransfer FrontierGluing GlobalDistribution \
    HierarchySchedule CriticalOrder ScheduleFromOrder \
    EulerWalk EulerExistence DistributionTour CriticalDistribution \
    MaskTransport TransferTransport LocalPortTransport MaskMixture GraphPortTransport \
    TrackOrdering CyclePathChart CycleGraphPorts CycleLocal CycleGraphMask \
    CycleClassLaw CycleGraphTransfer CycleTrackPairs CycleOutcomeGraph \
    OutcomeTransfer CycleKernelTransfer CycleMaskBalance CycleEdgeBudget \
    CycleInputMixture CycleRateSelection CycleKernelLaw \
    K5Quotient K5Local K5SemanticBits K5RootLaw K5GraphSupport K5ActualMask \
    K5GraphTransfer K5Rechart K5PortTransfer MixedCharts MixedCycleTransfer MixedHierarchy \
    CycleVertexTransfer CycleClassProjection CycleExactFlow MixedTheorem
fi
for module in "$@"; do
  printf '\nBuilding %s\n' "$module"
  lean -o "$build_dir/$module.olean" "$module.lean"
done
