import Polygon.OrbitWordParamConeLight

/-! # A finite physical polar criterion for sectors of opening at least π/2 -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector

lemma legal_of_no_grazing (hw : 0 < w)
    (h : ∀ j : ℤ, |ψ+2*j*w| ≠ π) : Legal (w,ψ) := by
  refine ⟨hw,fun hh => ?_⟩
  change cos (π^2 / w) = cos (π*ψ/w) at hh
  obtain ⟨j,hj|hj⟩ := Real.cos_eq_cos_iff.mp hh
  · apply h (-j)
    rw [Int.cast_neg,show ψ+2*(-(j:ℝ))*w = π from ?_,abs_of_pos pi_pos]
    field_simp at hj
    linear_combination hj
  · apply h (-j)
    rw [Int.cast_neg,show ψ+2*(-(j:ℝ))*w = -π from ?_,abs_neg,abs_of_pos pi_pos]
    field_simp at hj
    linear_combination hj

lemma small_index (hw : π/2 ≤ w) (ha : a ∈ Ioo 0 w) (hb : b ∈ Ioo 0 w)
    (e : Bool) {j : ℤ} (hj : |signedAngle a b e + 2*j*w| ≤ π) :
    j ∈ Icc (-1:ℤ) 1 := by
  have h₁ : -w < signedAngle a b e := by
    cases e <;> simp only [signedAngle,Bool.false_eq_true,if_false,if_true] <;>
      linarith [ha.1,hb.1,hb.2]
  have h₂ : signedAngle a b e < 2*w := by
    cases e <;> simp only [signedAngle,Bool.false_eq_true,if_false,if_true] <;>
      linarith [ha.1,ha.2,hb.1,hb.2]
  have hp := ha.1.trans ha.2
  obtain ⟨hl,hh⟩ := abs_le.mp hj
  constructor
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ -2 by exact_mod_cast (show j ≤ -2 by omega)) hp.le
    linarith
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_right
      (show 2 ≤ (j:ℝ) by exact_mod_cast (show 2 ≤ j by omega)) hp.le
    linarith

namespace Slab
variable {δ : ℝ} {x y : Plane}

/-- Only a finite list of images needs testing. In particular when the
time is later than the vertex arrival the distance conditions disappear. -/
def PolarSeparation (δ : ℝ) (x y : Plane) (T : ℝ) :=
  ‖x‖+‖y‖ ≠ T ∧ ∀ (e : Bool) (j : ℤ), j ∈ Icc (-1:ℤ) 1 →
    let φ := signedAngle (azimuth x) (azimuth y) e + 2*j*(π-δ)
    |φ| ≠ π ∧ (|φ| < π → imageDistance ‖x‖ ‖y‖ φ ≠ T)

lemma polar_conditions (hd : δ ∈ Ioo 0 π) (hw : π/2 ≤ π-δ)
    (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ)
    (hp : PolarSeparation δ x y T) (e : Bool) :
    Legal (physicalRays δ x y e).1 ∧ Avoids (physicalRays δ x y e) T := by
  have h₁ := (azimuth_data hd hx).2.1
  have h₂ := (azimuth_data hd hy).2.1
  refine ⟨legal_of_no_grazing (sub_pos.mpr hd.2) ?_,hp.1,?_⟩
  · exact fun j he => (hp.2 e j (small_index hw h₁ h₂ e he.le)).1 he
  exact fun j hj => (hp.2 e j (small_index hw h₁ h₂ e hj.le)).2 hj

theorem finite_criterion (hd : δ ∈ Ioo 0 π) (hw : π/2 ≤ π-δ)
    (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ)
    (hp : PolarSeparation δ x y T) : PhysicalDecay δ x y T :=
  polar_away (norm_pos_iff.mp (azimuth_data hd hx).1)
    (norm_pos_iff.mp (azimuth_data hd hy).1)
    (fun e => (polar_conditions hd hw hx hy hp e).1)
    (fun e => (polar_conditions hd hw hx hy hp e).2)

end Slab


end Polygon.Transfer.NormalForm.Cone
