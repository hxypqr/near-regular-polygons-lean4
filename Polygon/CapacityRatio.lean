import Polygon.Basic

/-! Stability of a regular quotient of two normalized corner factors.
All bounds are independent of the angular variable. -/
noncomputable section
namespace Polygon.Capacity

lemma quotient_error {a b f g c C M r : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (h₀ : c ≤ b)
    (hf : |f-a| ≤ M*r) (hg : |g-b| ≤ M*r) (hr : M*r ≤ c/2) :
    |f/g-a/b| ≤ (4*C*M/c^2)*r := by
  have hb' := hc.trans_le h₀
  have hg' : c/2 ≤ g := by linarith [(abs_le.mp hg).1]
  have hg₀ : 0 < g := by linarith
  have he : f/g-a/b = ((f-a)*b - (g-b)*a) / (g*b) := by field_simp; ring
  rw [he,abs_div,abs_of_pos (mul_pos hg₀ hb')]
  have hmr := (abs_nonneg _).trans hf
  calc
    _ ≤ (M*r*C+M*r*C) / (c/2*c) := by
      refine div_le_div₀ (add_nonneg (mul_nonneg hmr hC) (mul_nonneg hmr hC)) ?_ (by positivity)
        (mul_le_mul hg' h₀ hc.le hg₀.le)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hf hb (abs_nonneg _) hmr
      · rw [abs_mul]
        exact mul_le_mul hg ha (abs_nonneg _) hmr
    _ = _ := by ring

lemma quotient_derivative {f g c U M : ℝ} {df dg : Plane}
    (hc : 0 < c) (hg : c/2 ≤ g) (hf : |f| ≤ U) (hgu : |g| ≤ U)
    (hdf : ‖df‖ ≤ M) (hdg : ‖dg‖ ≤ M) :
    ‖(g^2)⁻¹ • (g • df - f • dg)‖ ≤ 8*U*M/c^2 := by
  have hU := (abs_nonneg _).trans hf
  have hM := (norm_nonneg _).trans hdf
  rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
  calc
    _ ≤ (U*M + U*M) / (c/2)^2 := by
      refine div_le_div₀ (by positivity) ?_ (by positivity)
        (pow_le_pow_left₀ (by positivity) hg 2)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul hgu hdf (norm_nonneg _) hU
      · rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul hf hdg (norm_nonneg _) hU
    _ = _ := by ring

end Polygon.Capacity
