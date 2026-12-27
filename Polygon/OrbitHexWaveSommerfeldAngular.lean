import Polygon.OrbitHexWaveSommerfeldSeries

/-! Closed forms and uniform bounds for the diffractive angular factor. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

def angular (d A B : ℝ) := (sine d (A+B) + sine d (A-B))/2

lemma angular_sum {d : ℝ} (hd : 0 < d) (A B : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * sin ((n+1:ℝ)*A) * cos ((n+1:ℝ)*B))
      (angular d A B) := by
  refine (((sine_sum hd (A+B)).add (sine_sum hd (A-B))).div_const 2).congr_fun ?_
  intro n
  rw [mul_add (n+1:ℝ) A B,mul_sub (n+1:ℝ) A B]
  linear_combination (exp (-((n+1:ℝ)*d))/2) * two_mul_sin_mul_cos ((n+1:ℝ)*A) ((n+1:ℝ)*B)

lemma angular_continuous {d : ℝ} (hd : 0 < d) (A B : ℝ) :
    ContinuousAt (fun x => angular x A B) d := by
  have hs (a : ℝ) : ContinuousAt (fun x => sine x a) d :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) (den_pos hd a).ne')
  exact ((hs (A+B)).add (hs (A-B))).div_const _

lemma sine_bound (a : ℝ) : ∃ C : ℝ, ∀ d : ℝ, 0 < d → ‖sine d a‖ ≤ C := by
  rcases (cos_le_one a).eq_or_lt with ha|ha
  · have hs : sin a = 0 := by nlinarith [sin_sq_add_cos_sq a]
    exact ⟨0,fun _ _ => by simp [sine,hs]⟩
  refine ⟨1 / (2*(1-cos a)),fun d hd => ?_⟩
  rw [sine,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos (by norm_num) (den_pos hd a))]
  exact div_le_div₀ zero_le_one (abs_sin_le_one _) (by linarith) (by linarith [one_le_cosh d])

lemma angular_bound (A B : ℝ) : ∃ C : ℝ, ∀ d : ℝ, 0 < d → ‖angular d A B‖ ≤ C := by
  obtain ⟨C,hC⟩ := sine_bound (A+B)
  obtain ⟨D,hD⟩ := sine_bound (A-B)
  refine ⟨(C+D)/2,fun d hd => ?_⟩
  rw [angular,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (hC _ hd) (hD _ hd))) (by norm_num)

lemma weight_integrable {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun y => exp (u*(-cosh y))) (Ioi (0:ℝ)) := by
  refine (integrableOn_exp_mul_Ioi (by linarith : -u/2 < 0) 0).mono'
    (show Continuous (fun y => exp (u*(-cosh y))) by fun_prop).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  have hh : y/2 ≤ cosh y := by
    rw [cosh_eq]
    linarith [add_one_le_exp y,exp_pos (-y)]
  nlinarith

end Polygon.CornerRate.Angle.Sommerfeld
