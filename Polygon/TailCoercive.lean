import Polygon.TailRealChange

/-! # Coercivity from the reference identity and operator norm continuity -/
noncomputable section
namespace Polygon.Tail.Physical
open Filter Topology OrbitMark
open scoped InnerProductSpace

lemma form_bound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : F →L[ℂ] F) (hA : ‖A - 1‖ < 1 / 2) (x : F) (s : ℝ)
    (he : ⟪x,A x⟫_ℂ = (s:ℂ)) : |s - ‖x‖^2| ≤ (1/2) * ‖x‖^2 := by
  have h := (norm_inner_le_norm (𝕜 := ℂ) x ((A - 1) x)).trans
    (mul_le_mul_of_nonneg_left ((A-1).le_opNorm x) (norm_nonneg x))
  have e : ⟪x,(A - 1) x⟫_ℂ = ((s - ‖x‖^2:ℝ) : ℂ) := by
    rw [sub_apply,one_apply_eq_self,inner_sub_right,he,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [e,Complex.norm_real,Real.norm_eq_abs] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hA.le (sq_nonneg ‖x‖)])

variable {n : ℕ} [NeZero n]

lemma near_form {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : Fin n → Fan.Block F E) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ x : F, ∀ s : ℝ,
      ⟪x,(Fan.forms T (Fan.chart n p)).1 x⟫_ℂ = (s:ℂ) →
        |s - ‖x‖^2| ≤ (1/2)*‖x‖^2 := by
  have he := (Fan.chart n).continuous.continuousAt (x:=0)
  have ha : ContinuousAt (Fan.forms T) (Fan.chart n 0) := by
    rw [map_zero]
    exact (Fan.analytic_forms T).continuousAt
  have h₁ := (ha.comp he).fst
  have h₂ : ∀ᶠ p in 𝓝 (0 : space n), ‖(Fan.forms T (Fan.chart n p)).1 - 1‖ < 1/2 := by
    have lt : ‖(Fan.forms T (Fan.chart n 0)).1 - 1‖ < 1/2 := by
      rw [map_zero,Fan.forms_zero]
      norm_num
    exact (h₁.sub (continuousAt_const (y:=(1:Operators F)))).norm.eventually (gt_mem_nhds lt)
  filter_upwards [h₂] with p hp
  exact form_bound _ hp

set_option maxHeartbeats 600000 in
lemma bound (R : Body) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ u : H R,
      |energy p u u - ‖u‖^2| ≤ (1/2) * ‖u‖^2 := by
  filter_upwards [near_form (block R : Blocks n R)] with p hp u
  have h := hp _ _ (test p u u 0 0).1
  simpa [CX.norm_sq] using h

end Polygon.Tail.Physical
