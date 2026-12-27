import Polygon.HeatSpectrumPlanar

/-! # Rigidity data with one ordered spectrum for every admissible exponent -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Capacity.Dirichlet
  Hinge.Tent Clusters SideKernel
attribute [local instance] Construction.realSpace Construction.realBorel
  CornerRate.pathSpace CornerRate.pathBorel Dirichlet.separable
variable {n : ℕ} [NeZero n] {R : Body}

set_option maxHeartbeats 2500000 in
theorem rank_fixed_spectrum (hn : 3 ≤ n) (hR : Regular n R)
    (H : RankInput hn hR) : FixedSpectrum n R := by
  let U := ((physicalHeat hn hR).chart hR
    (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR
  have hp : HelmInputs hn hR U (SideKernel.canonical hn hR) (groundWeight n R) :=
    MovingEstimates.helm (moving_estimates hn hR) rfl
  have tr := canonical_traces hn hR
  have hq := actual_weight hn hR
  have ground := actual_ground hn hR
  obtain ⟨σ,d,hd,he,lead⟩ := (extension R 0).lead hn hR ground
  have symm := tr.symmetry hn hR
  have hb := tr.boundary hn hR ground hq
  exact planar_fixed hn hR Sector.classical_polygon H _ symm _ hq
    (hp.continuous.cartesian.corner rfl |>.boundary rfl |>.bessel.series)
    tr.cont (FourBridge.joint n) (SideKernel.bridge_values hn hR symm
      (FourBridge.polygon_comparison hn hR) hb) (tr.one hn hR ground hq)
    hd he lead (FourBridge.wedge_formula hn)

end Polygon

