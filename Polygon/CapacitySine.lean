import Mathlib

/-! Extraction of angular sine coefficients on the normalized sector arc. -/
noncomputable section
namespace Polygon.Capacity.Arc
open Real MeasureTheory

lemma integral_frequency (k : ℤ) :
    (∫ t in (0:ℝ)..π, cos (k*t)) = if k = 0 then π else 0 := by
  split_ifs with hk
  · simp [hk]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => sin (k*u)/k) (cos (k*t)) t := by
    have h := (((hasDerivAt_id' t).const_mul (k:ℝ)).sin).div_const (k:ℝ)
    rwa [mul_one,mul_div_cancel_right₀ _ hk'] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => cos (k*t)) by fun_prop).intervalIntegrable _ _)]
  simp [sin_int_mul_pi]

def basis (n : ℕ) (t : ℝ) := sin (((n+1:ℕ):ℝ)*t)

lemma continuous_basis (n : ℕ) : Continuous (basis n) := by unfold basis; fun_prop

theorem orthogonal (m n : ℕ) :
    (∫ t in (0:ℝ)..π, basis m t * basis n t) = if m = n then π/2 else 0 := by
  let k : ℤ := ↑m - ↑n
  let l : ℤ := ↑m + ↑n + 2
  have hk : k = 0 ↔ m = n := by unfold k; omega
  have hl : l ≠ 0 := by unfold l; omega
  have he (t : ℝ) : 2 * (basis m t * basis n t) = cos (k*t) - cos (l*t) := by
    unfold basis k l
    rw [← mul_assoc,two_mul_sin_mul_sin]
    push_cast
    ring_nf
  have hi (j : ℤ) : IntervalIntegrable (fun t : ℝ => cos (j*t)) volume 0 π :=
    (show Continuous (fun t : ℝ => cos (j*t)) by fun_prop).intervalIntegrable _ _
  have hh : 2 * (∫ t in (0:ℝ)..π, basis m t * basis n t) =
      (if m = n then π else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hi k) (hi l),
      integral_frequency k,integral_frequency l,if_neg hl,sub_zero]
    simp only [hk]
  split_ifs at hh ⊢ <;> linarith

end Polygon.Capacity.Arc
