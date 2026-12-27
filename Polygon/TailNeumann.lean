import Polygon.TailDecay

/-! Inversion estimate in a noncommutative Banach algebra. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Metric

variable {A W : Type} [NormedRing A] [CompleteSpace A] [Nontrivial A]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem small_inverse (u : Aˣ) (d : A) (h : ‖(↑u⁻¹:A)‖ * ‖d‖ ≤ 1/2) :
    IsUnit ((u:A)+d) ∧ ‖Ring.inverse ((u:A)+d)‖ ≤ 2 * ‖(↑u⁻¹:A)‖ := by
  have hlt : ‖d‖ < ‖(↑u⁻¹:A)‖⁻¹ := by
    rw [← one_div,lt_div_iff₀ (norm_pos_iff.mpr (u⁻¹).ne_zero)]
    linarith
  have hu : IsUnit ((u:A)+d) := (u.add d hlt).isUnit
  refine ⟨hu,?_⟩
  let y := Ring.inverse ((u:A)+d)
  have hy : ((u:A)+d)*y = 1 := Ring.mul_inverse_cancel _ hu
  have hid : y = (↑u⁻¹:A) - (↑u⁻¹:A)*d*y := by
    have he := congrArg (fun z => (↑u⁻¹:A)*z) hy
    change (↑u⁻¹:A)*(((u:A)+d)*y) = (↑u⁻¹:A)*1 at he
    rw [← mul_assoc,mul_add,Units.inv_mul,add_mul,one_mul,mul_one] at he
    exact eq_sub_iff_add_eq.mpr he
  have hm : ‖(↑u⁻¹:A)*d*y‖ ≤ 1/2 * ‖y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans h) (norm_nonneg _))
  have hk := norm_sub_le (↑u⁻¹:A) ((↑u⁻¹:A)*d*y)
  rw [← hid] at hk
  change ‖y‖ ≤ _
  linarith

variable [NormedAlgebra ℂ A]

theorem ball_inverse {c H b C : ℝ} (hH : 0 ≤ H) (hb : 0 < b) (hC : 0 < C)
    (hc' : b*C*c ≤ 1/2) (u : Aˣ) (hu : ‖(↑u⁻¹:A)‖ ≤ b*(1+H))
    (d : W → A) (hd : AnalyticOnNhd ℂ d (ball 0 (window c H)))
    (hd' : ∀ z ∈ ball 0 (window c H), ‖d z‖ ≤ C*‖z‖) :
    AnalyticOnNhd ℂ (fun z => Ring.inverse ((u:A)+d z)) (ball 0 (window c H)) ∧
    ∀ z ∈ ball 0 (window c H), ‖Ring.inverse ((u:A)+d z)‖ ≤ 2 * (b*(1+H)) := by
  have hi (z : W) (hz : z ∈ ball 0 (window c H)) :
      IsUnit ((u:A)+d z) ∧ ‖Ring.inverse ((u:A)+d z)‖ ≤ 2 * ‖(↑u⁻¹:A)‖ := by
    apply small_inverse
    have h := hd' z hz
    rw [mem_ball,dist_zero_right] at hz
    refine (mul_le_mul hu (h.trans (mul_le_mul_of_nonneg_left hz.le hC.le))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [window,show b*(1+H)*(C*(c/(1+H))) = b*C*c by field_simp]
    exact hc'
  refine ⟨fun z hz => ?_,fun z hz => (hi z hz).2.trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))⟩
  exact (analyticAt_inverse (𝕜:=ℂ) (hi z hz).1.unit).comp (f := fun x => (u:A)+d x)
    ((analyticAt_const (v:=(u:A))).add (hd z hz))

end Polygon.Tail
