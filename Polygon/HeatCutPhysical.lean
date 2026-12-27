import Polygon.HeatCutUniform
import Polygon.BridgeEdgeTheorem

/-! # Uniform cut data for every regular reference

Neither the wave calculation nor the rank of the marked heat row is
used in the construction of the common class of cut responses. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology MeasureTheory CornerRate Capacity SideKernel Hinge.Tent Clusters

attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

set_option maxHeartbeats 2000000 in
private theorem physical_cuts (hn : 3 ≤ n) (hR : Regular n R) :
    UniformCuts R (Contact.Q hn hR) ∧
    ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) →
      ∃ s L : ℝ, 0 < s ∧ 0 < L ∧ ∀ K, gap K R < s →
        Metric.hausdorffDist (Contact.Q hn hR K).pts K.pts ≤ L * loss (Contact.Q hn hR) K ^ α := by
  let D := ((physicalHeat hn hR).chart hR
    (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR
  have hD : D.Q = Contact.Q hn hR := rfl
  have hq := actual_weight hn hR
  have proj := HelmInputs.hinge (MovingEstimates.helm (moving_estimates hn hR) hD) hD hq
  refine ⟨?_, fun α ha hu => uniform_sector_cost D (first_gap R) ha (proj.sectorData hn α ha hu)⟩
  have ground := actual_ground hn hR
  have tr := canonical_traces hn hR
  have symm := tr.symmetry hn hR
  let fold := Side.folding hn hR symm
  have kernel := bridge_values hn hR symm (FourBridge.polygon_comparison hn hR)
    (tr.boundary hn hR ground hq)
  have h₀ := tr.one hn hR ground hq
  obtain ⟨σ,d,hd,he,lead⟩ := (extension R 0).lead hn hR ground
  let ν := (n:ℝ)/(n-2:ℝ)
  have hν : 1 < ν := corner_order hn
  obtain ⟨a₀,a₁,η,h₁,h₂,hη,hη',density⟩ := density_of_trace hd he lead
  have small := (FourBridge.wedge_formula hn).small hν hη'
  have h₃ := Wedge.constant_pos hν
  obtain ⟨M,hM,hg⟩ := kernel.power hn hR hq tr.cont density h₁ small hν hη hη'
  have hp : 0 ≤ 1+ν := by linarith
  have growth := growth_of_power tr.cont (eigen_nonneg R) hp hM.le hg
  have hj : ∀ᶠ t in 𝓝[>] (0:ℝ), Hinge.Corner fold.profile
      (a₀*seed R/a₁) (Wedge.constant ν/a₀) ν η t := by
    filter_upwards [self_mem_nhdsWithin,Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)]
      with t ht ht'
    exact kernel.corner hn hR growth tr.cont h₀ h₁ h₂ h₃ hη hη' density small ht ht'.2
  have bridge := kernel.bridge hn hR hq tr.cont growth
    (div_pos (mul_pos h₁ (seed_pos R)) h₂) (div_pos h₃ h₁) hν hη hj
  have limits := boundary_limits_rotated proj.rotated growth
    (fun h => Selection.spectral_continuity scaled_inclusion h) (first_gap R)
  exact uniform_of_boundary D limits growth (fold.side growth tr.cont) bridge

theorem physical_cut_limits (hn : 3 ≤ n) (hR : Regular n R) :
    UniformCuts R (Contact.Q hn hR) :=
  (physical_cuts hn hR).1

theorem physical_sector_cost (hn : 3 ≤ n) (hR : Regular n R)
    {α : ℝ} (ha : 0 < α) (hu : α < ((n:ℝ)-2)/(2*n)) :
    ∃ s L : ℝ, 0 < s ∧ 0 < L ∧ ∀ K, gap K R < s →
      Metric.hausdorffDist (Contact.Q hn hR K).pts K.pts ≤ L * loss (Contact.Q hn hR) K ^ α :=
  (physical_cuts hn hR).2 α ha hu

end Polygon.HeatSample

