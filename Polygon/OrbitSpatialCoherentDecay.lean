import Polygon.OrbitSpatialCoherentCurved
import Polygon.OrbitSpatialCoherentRadialGain

/-! # Nonstationary radial decay from unmodulated amplitudes at packet scale -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail Shear.Billiard.Angular
variable {r R c : ℝ}

theorem radial_rapid (m : ℕ) (hc : 0 < c) (hr : 0 < r) (R b q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ (v ξ : Plane) (κ M : ℝ) (a : Plane → ℂ),
    ‖v‖ ∈ Icc r R → |κ| ≤ R → 0 ≤ M →
    c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir v‖ →
    BallJets a d (M*h^b) →
    ‖radialIntegral v ξ (√h) κ a‖ ≤ C * M * h^q * weight ξ := by
  obtain ⟨d,hd⟩ := radial_gain m hc b q
  obtain ⟨T,ht,he⟩ := curved_uniform hr R d
  refine ⟨d,jetLoss d * T,by unfold jetLoss; positivity,?_⟩
  have hl : ∀ᶠ h in 𝓝[>] (0:ℝ), √h < r/2 :=
    (Real.continuous_sqrt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto.eventually
      (gt_mem_nhds (by rw [Real.sqrt_zero]; positivity))
  filter_upwards [hd,hl,self_mem_nhdsWithin] with h hg hu hh v ξ κ M a hv hk hm hξ ha
  change 0 < h at hh
  have hp : (v,√h,κ) ∈ bounded r R :=
    ⟨⟨Metric.mem_closedBall.mpr (by simpa using hv.2),hv.1⟩,
      ⟨Real.sqrt_nonneg h,hu.le⟩,abs_le.mp hk⟩
  have hs (u : Plane) (hn : a u ≠ 0) : √h * ‖u‖ < ‖v‖ := by
    simpa only [abs_of_nonneg (Real.sqrt_nonneg h)] using
      regular_of_mem hr hp (ha.supported (subset_closure hn))
  have hb := he v _ κ hp a (M*h^b) (by positivity) ha
  rw [← mul_assoc] at hb
  rw [mul_assoc (jetLoss d)]
  exact hg v ξ κ _ a (mul_nonneg ht hm) hs hξ hb

end Polygon.Transfer.NormalForm.Sectors.Coherent
