import Polygon.CapacityBessel

/-! The regularized Bessel series solves its differential equation
at every point of the closed unit interval, including zero. -/
noncomputable section
namespace Polygon.Capacity.Bessel
open Real Finset Set

lemma recurrence {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    4 * ((n:ℝ)+1) * (a+n+1) * coeff a (n+1) = -coeff a n := by
  have hp : 0 < ∏ k ∈ range n, (a + k + 1) :=
    prod_pos fun k _ => by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have h : 0 < a + n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [coeff,coeff,prod_range_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

def ddterm (a : ℝ) (n : ℕ) (z : ℝ) :=
  coeff a n * ((n:ℝ) * (((n-1:ℕ):ℝ) * z^(n-1-1)))

def ddF (a z : ℝ) := ∑' n, ddterm a n z

lemma dd_major {a : ℝ} (ha : 1 ≤ a) (n : ℕ) (z : ℝ) (hz : z ∈ Ioo (-2:ℝ) 2) :
    ‖ddterm a n z‖ ≤ (n:ℝ)^2 * (1/2:ℝ)^n := by
  rw [ddterm,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n-1))]
  have h : |z|^(n-1-1) ≤ (2:ℝ)^n :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hz).le _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hn : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  refine (mul_le_mul (coeff_bound ha n)
    (mul_le_mul_of_nonneg_left (mul_le_mul hn h (by positivity) (by positivity))
      (Nat.cast_nonneg n)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_left_comm,mul_left_comm (((1:ℝ)/4)^n),← mul_pow]
  norm_num
  ring

theorem derivative_dF {a z : ℝ} (ha : 1 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasDerivAt (dF a) (ddF a z) z ∧
    4 * (z * ddF a z + (a+1) * dF a z) = -F a z := by
  have h : z ∈ Ioo (-2:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hs : Summable (fun n => dterm a n z) :=
    Summable.of_norm_bounded major_sum (fun n => derivative_major ha n z h)
  have hg := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have ht : Summable (fun n => ddterm a n z) :=
    Summable.of_norm_bounded hg (fun n => dd_major ha n z h)
  constructor
  · apply hasDerivAt_tsum_of_isPreconnected (g := dterm a) (g' := ddterm a)
      hg isOpen_Ioo isPreconnected_Ioo _ (dd_major ha) h hs h
    intro n y _
    exact ((hasDerivAt_pow (n-1) y).const_mul (n:ℝ)).const_mul _
  · have hx := ((ht.hasSum.mul_left z).add (hs.hasSum.mul_left (a+1))).mul_left 4
    apply hx.unique
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
    simp only [ddterm,dterm,Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    apply (summable ha (show |z| ≤ 1 by rwa [abs_of_nonneg hz])).hasSum.neg.congr_fun
    intro n
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [← neg_mul,← recurrence ha n]
    cases n with
    | zero => norm_num; ring
    | succ n =>
      simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
      ring

end Polygon.Capacity.Bessel
