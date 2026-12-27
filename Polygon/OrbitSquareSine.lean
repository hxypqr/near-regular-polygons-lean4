import Mathlib

/-! The real sine system on the unit interval. The orthogonality
identity uses the unnormalised one-dimensional functions. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
open scoped Polynomial

def wave (m : ℕ) (x : ℝ) : ℝ := sin (m * π * x)

lemma wave_cont (m : ℕ) : Continuous (wave m) := by unfold wave; fun_prop

lemma wave_bound (m : ℕ) (x : ℝ) : ‖wave m x‖ ≤ 1 := abs_sin_le_one _

lemma wave_memLp (m : ℕ) :
    MemLp (wave m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound (wave_cont m).aestronglyMeasurable 1
    (Eventually.of_forall (wave_bound m))

private lemma cosine_integral (k : ℤ) :
    (∫ x in Icc (0:ℝ) 1, cos (k * π * x)) = if k = 0 then (1:ℝ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (k:ℝ)*π ≠ 0 := mul_ne_zero (by exact_mod_cast hk) pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left cos hk', integral_cos]
  simp [sin_int_mul_pi, hk]

theorem orthogonal_Icc {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∫ x in Icc (0:ℝ) 1, wave m x * wave n x) = if m = n then 1/2 else 0 := by
  have hi (k : ℤ) : IntegrableOn (fun x => cos (k*π*x)) (Icc (0:ℝ) 1) :=
    (show Continuous (fun x : ℝ => cos (k*π*x)) by fun_prop).continuousOn.integrableOn_Icc
  have he (x : ℝ) : 2 * (wave m x * wave n x) =
      cos ((((m:ℤ)-n:ℤ):ℝ) * π*x) - cos ((((m:ℤ)+n:ℤ):ℝ) * π*x) := by
    rw [← mul_assoc, wave, wave, two_mul_sin_mul_sin]
    push_cast
    ring_nf
  have hz : (m:ℤ)+n ≠ 0 := by omega
  have hh : 2 * (∫ x in Icc (0:ℝ) 1, wave m x * wave n x) =
      if m = n then 1 else 0 := by
    rw [← integral_const_mul]
    simp_rw [he]
    rw [integral_sub (hi _) (hi _), cosine_integral, cosine_integral, if_neg hz, sub_zero]
    simp [sub_eq_zero]
  split_ifs at hh ⊢ <;> linarith

theorem orthogonal {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∫ x in Ioo (0:ℝ) 1, wave m x * wave n x) = if m = n then 1/2 else 0 :=
  integral_Icc_eq_integral_Ioo.symm.trans (orthogonal_Icc hm hn)

variable {f : ℝ → ℝ}

private lemma recursion_wave (m : ℕ) (x : ℝ) :
    2 * (wave (m+1) x * cos (π*x)) = wave m x + wave (m+2) x := by
  unfold wave
  rw [← mul_assoc, two_mul_sin_mul_cos]
  push_cast
  ring_nf

/-- Orthogonality is preserved by multiplication by powers of the
fundamental cosine. The boundary case uses the vanishing zeroth sine. -/
private lemma moments (hf : IntegrableOn f (Icc (0:ℝ) 1))
    (h : ∀ m : ℕ, 0 < m → (∫ x in Icc (0:ℝ) 1, f x * wave m x) = 0)
    (k m : ℕ) :
    (∫ x in Icc (0:ℝ) 1, cos (π*x)^k * (f x * wave m x)) = 0 := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [wave]
    | succ m => simpa only [pow_zero, one_mul] using h _ (Nat.succ_pos m)
  | succ k ih =>
    cases m with
    | zero => simp [wave]
    | succ m =>
      have hi (j : ℕ) :
          IntegrableOn (fun x => cos (π*x)^k * (f x * wave j x)) (Icc (0:ℝ) 1) :=
        IntegrableOn.continuousOn_mul
          (show Continuous (fun x : ℝ => cos (π*x)^k) by fun_prop).continuousOn
          (hf.mul_continuousOn (wave_cont j).continuousOn isCompact_Icc) isCompact_Icc
      have he (x : ℝ) :
          2 * (cos (π*x)^(k+1) * (f x * wave (m+1) x)) =
            cos (π*x)^k * (f x * wave m x) + cos (π*x)^k * (f x * wave (m+2) x) := by
        linear_combination (cos (π*x)^k * f x) * recursion_wave m x
      apply (mul_eq_zero.mp (show 2 *
        (∫ x in Icc (0:ℝ) 1, cos (π*x)^(k+1) * (f x * wave (m+1) x)) = 0 from ?_)).resolve_left
        two_ne_zero
      rw [← integral_const_mul]
      simp_rw [he]
      rw [integral_add (hi _) (hi _), ih, ih, add_zero]

theorem polynomial_test (hf : IntegrableOn f (Icc (0:ℝ) 1))
    (h : ∀ m : ℕ, 0 < m → (∫ x in Icc (0:ℝ) 1, f x * wave m x) = 0)
    (p : ℝ[X]) :
    (∫ x in Icc (0:ℝ) 1, p.eval (cos (π*x)) * (f x * wave 1 x)) = 0 := by
  have hi (q : ℝ[X]) :
      IntegrableOn (fun x => q.eval (cos (π*x)) * (f x * wave 1 x)) (Icc (0:ℝ) 1) :=
    IntegrableOn.continuousOn_mul
      (q.continuous.comp (show Continuous (fun x : ℝ => cos (π*x)) by fun_prop)).continuousOn
      (hf.mul_continuousOn (wave_cont 1).continuousOn isCompact_Icc) isCompact_Icc
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, add_mul]
    rw [integral_add (hi _) (hi _), hp, hq, add_zero]
  | monomial k a =>
    simp_rw [Polynomial.eval_monomial, mul_assoc a]
    rw [integral_const_mul, moments hf h, mul_zero]

end Polygon.Square.Sine
