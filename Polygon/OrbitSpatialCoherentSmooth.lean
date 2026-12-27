import Polygon.OrbitSpatialCoherent

/-! # Smooth unit-mass packet windows of arbitrary positive radius -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open scoped ContDiff

theorem small_profile {r : ℝ} (hr : 0 < r) :
    ∃ G : Profile, ContDiff ℝ ∞ G.g ∧ Function.support G.g = Metric.ball 0 r := by
  let φ : ContDiffBump (0 : Plane) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hs : Trials.Smooth φ := ⟨φ.contDiff,φ.hasCompactSupport⟩
  have h₀ : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ,(half_pos hr).le])
  have hm : 0 < Trials.mass φ := integral_pos_of_integrable_nonneg_nonzero
    (hs.cd.continuous.pow 2) hs.mass_int (fun _ => sq_nonneg _) (x:=0) (by simp [h₀])
  let c := (√(Trials.mass φ))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hu := hs.scale c
  let f : Plane → ℂ := fun z => ↑(c * φ z)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hu.cd
  have hb (z : Plane) : ‖f z‖ = c * φ z := by
    rw [show f z = ↑(c*φ z) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc.le φ.nonneg)]
  have h₁ : Integrable (fun z => ‖f z‖^2) := by
    simp_rw [hb]
    exact hu.mass_int
  have h₂ : (∫ z, ‖f z‖^2) = 1 := by
    simp_rw [hb]
    change Trials.mass (c • ⇑φ) = 1
    rw [Trials.mass_scale,show c^2 = (Trials.mass φ)⁻¹ by unfold c; rw [inv_pow,Real.sq_sqrt hm.le],inv_mul_cancel₀ hm.ne']
  refine ⟨⟨f,hf.continuous.measurable,⟨c,fun z => (hb z).le.trans
    (mul_le_of_le_one_right hc.le φ.le_one)⟩,h₁,h₂⟩,hf,?_⟩
  change Function.support f = Metric.ball 0 φ.rOut
  rw [← φ.support_eq]
  ext z
  simp [Function.mem_support,f,hc.ne']

end Polygon.Transfer.NormalForm.Sectors.Coherent
