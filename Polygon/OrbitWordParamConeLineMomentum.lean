import Polygon.OrbitWordParamConeLineInterior

/-! # Stationarity requires a straight unfolded trajectory with equal frequencies -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {z : Foci}

def unitLeg (x y : Plane) := (dist x y)⁻¹ • (x-y)

lemma unit_norm {x y : Plane} (hx : x ≠ y) : ‖unitLeg x y‖ = 1 := by
  rw [unitLeg,norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,
    inv_mul_cancel₀ (dist_ne_zero.mpr hx)]

lemma unit_restore {x y : Plane} (hx : x ≠ y) : dist x y • unitLeg x y = x-y := by
  rw [unitLeg,smul_smul,mul_inv_cancel₀ (dist_ne_zero.mpr hx),one_smul]

lemma straight_segment {x y w : Plane} (hx : x ≠ y) (hw : x ≠ w)
    (he : unitLeg x y = -unitLeg x w) :
    dist x y + dist x w = dist y w := by
  have hh : (dist x y + dist x w) • unitLeg x w = y-w := by
    rw [add_smul,unit_restore hw,← neg_neg (unitLeg x w),← he,smul_neg,unit_restore hx]
    abel
  rw [dist_eq_norm y w,←hh,norm_smul,unit_norm hw,mul_one,Real.norm_of_nonneg (by positivity)]

lemma aligned (ha : z.1 ≠ z.2.1) (hb : z.1 ≠ z.2.2.1)
    (hp : 0 < p₁ z) (hq : 0 < p₂ z) (he : imbalance z = 0) :
    p₁ z = p₂ z ∧ dist z.1 z.2.1 + dist z.1 z.2.2.1 = dist z.2.1 z.2.2.1 := by
  have hh : p₁ z • unitLeg z.1 z.2.1 = -(p₂ z • unitLeg z.1 z.2.2.1) := by
    rw [unitLeg,unitLeg,smul_smul,smul_smul,← div_eq_mul_inv,← div_eq_mul_inv]
    exact eq_neg_of_add_eq_zero_left he
  have h : p₁ z = p₂ z := by
    have hv := congrArg norm hh
    rw [norm_neg,norm_smul,norm_smul,unit_norm ha,unit_norm hb,Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg hq.le,mul_one,mul_one] at hv
    exact hv
  rw [← h,←smul_neg] at hh
  exact ⟨h,straight_segment ha hb (smul_right_injective _ hp.ne' hh)⟩

theorem not_aligned (ha : z.1 ≠ z.2.1) (hb : z.1 ≠ z.2.2.1)
    (hp : 0 < p₁ z) (hq : 0 < p₂ z)
    (hs : p₁ z ≠ p₂ z ∨ dist z.1 z.2.1 + dist z.1 z.2.2.1 ≠ dist z.2.1 z.2.2.1) :
    ∃ d : ℝ, 0 < d ∧ ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      Function.support f ⊆ Metric.closedBall z.1 (d/2) →
      ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
        ∀ w ∈ Metric.closedBall z d, ‖∫ y, integrand W V f T h w y‖ ≤ C*h^k := by
  have he : imbalance z ≠ 0 := by
    intro he
    obtain ⟨he,hf⟩ := aligned ha hb hp hq he
    exact hs.elim (fun h => h he) (fun h => h hf)
  let v := ‖imbalance z‖⁻¹ • imbalance z
  have h₀ : 0 < ‖imbalance z‖ := norm_pos_iff.mpr he
  have hv : Good v z := by
    refine ⟨ha,hb,hp.ne',hq.ne',?_⟩
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  apply interior_pass hv
  unfold v
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h₀.ne']

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
