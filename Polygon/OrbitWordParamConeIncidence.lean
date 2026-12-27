import Polygon.OrbitWordParamConeClosed

/-! # The exceptional incidence lines of an infinite planar sector -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric Tangential Construction

lemma azimuth_data (hd : δ ∈ Ioo 0 π) {x : Plane} (hx : x ∈ cone δ) :
    0 < ‖x‖ ∧ azimuth x ∈ Ioo 0 (π-δ) ∧ point (azimuth x) (‖x‖^2) = x := by
  obtain ⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩ := point_onto hd hx
  change a ∈ Ioo 0 (π-δ) at ha
  change 0 < t at ht
  have hz := point_azimuth ⟨ha.1.le,ha.2.le.trans (sub_le_self _ hd.1.le)⟩ ht
  change 0 < ‖point a t‖ ∧ azimuth (point a t) ∈ _ ∧
    point (azimuth (point a t)) (‖point a t‖^2) = point a t
  rw [hz,point_norm a ht.le]
  have he : ‖point a t‖ = sqrt t :=
    (sqrt_sq (norm_nonneg _)).symm.trans (congrArg sqrt (point_norm _ ht.le))
  exact ⟨he.symm ▸ sqrt_pos.mpr ht,ha,rfl⟩

lemma avoid_ray (hd : δ ∈ Ioo 0 π) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∈ cone δ → azimuth x ≠ a := by
  have hne : face (-a) ≠ 0 := by
    intro h
    have hv := face_point (a+π/2) 1 (-a)
    rw [h,LinearMap.zero_apply,show -a+(a+π/2) = π/2 by ring,sin_pi_div_two,sqrt_one] at hv
    norm_num at hv
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_submodule volume
    (LinearMap.ker (face (-a))) (mt LinearMap.ker_eq_top.mp hne))
  intro x hx
  push Not at hx
  obtain ⟨hx,he⟩ := hx
  rw [SetLike.mem_coe,LinearMap.mem_ker,← (azimuth_data hd hx).2.2,he,face_point,
    neg_add_cancel,sin_zero,mul_zero,neg_zero]

def admissible (ω ψ : ℝ) := regular (π/ω) (π*ψ/ω)

lemma avoid_shift (hd : δ ∈ Ioo 0 π) {ω : ℝ} (hω : 0 < ω) (a : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∈ cone δ →
      admissible ω (a - azimuth y) ∧ admissible ω (a + azimuth y) := by
  have h : ∀ᵐ y ∂(volume : Measure Plane), ∀ j : ℤ, y ∈ cone δ →
      |(π*(a - azimuth y)/ω + j*(2*π))/(π/ω)| ≠ π ∧
      |(π*(a + azimuth y)/ω + j*(2*π))/(π/ω)| ≠ π := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [avoid_ray hd (a+2*j*ω-π),avoid_ray hd (a+2*j*ω+π),
      avoid_ray hd (π-a-2*j*ω),avoid_ray hd (-π-a-2*j*ω)] with y h₁ h₂ h₃ h₄ hy
    have he (ψ : ℝ) : (π*ψ/ω + j*(2*π))/(π/ω) = ψ + 2*j*ω := by field_simp
    rw [he,he]
    constructor
    · intro heq
      rcases (abs_eq pi_pos.le).mp heq with heq|heq
      · exact h₁ hy (by linarith)
      · exact h₂ hy (by linarith)
    · intro heq
      rcases (abs_eq pi_pos.le).mp heq with heq|heq
      · exact h₃ hy (by linarith)
      · exact h₄ hy (by linarith)
  filter_upwards [h] with y hy hm
  exact ⟨fun j => (hy j hm).1,fun j => (hy j hm).2⟩

end Polygon.CornerRate.Sector
