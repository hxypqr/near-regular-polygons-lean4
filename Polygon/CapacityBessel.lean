import Mathlib

/-! Uniform control of the regularized Bessel factor in the corner
expansion for all real orders a ≥ 1 and 0 ≤ z ≤ 1. -/
noncomputable section
namespace Polygon.Capacity.Bessel
open Real Finset Set

def coeff (a : ℝ) (n : ℕ) :=
  (-(1:ℝ)/4)^n / ((n.factorial:ℝ) * ∏ k ∈ range n, (a + k + 1))

def F (a z : ℝ) := ∑' n : ℕ, coeff a n * z^n

lemma coeff_zero (a : ℝ) : coeff a 0 = 1 := by simp [coeff]

lemma coeff_bound {a : ℝ} (ha : 1 ≤ a) (n : ℕ) : |coeff a n| ≤ (1/4:ℝ)^n := by
  have hp : 1 ≤ (n.factorial:ℝ) * ∏ k ∈ range n, (a + k + 1) := by
    refine one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n)
      (one_le_prod fun k _ => ?_)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [coeff,abs_div,abs_pow,abs_of_nonneg (zero_le_one.trans hp)]
  norm_num
  exact div_le_self (by positivity) hp

lemma summable {a z : ℝ} (ha : 1 ≤ a) (hz : |z| ≤ 1) :
    Summable (fun n : ℕ => coeff a n * z^n) := by
  apply Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)).trans
    (coeff_bound ha n)

theorem remainder {a z : ℝ} (ha : 1 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |F a z - 1| ≤ z/3 := by
  have hf := summable ha (show |z| ≤ 1 by rwa [abs_of_nonneg hz])
  rw [F,hf.tsum_eq_zero_add,coeff_zero,pow_zero,one_mul,add_sub_cancel_left,← Real.norm_eq_abs]
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  refine (tsum_of_norm_bounded (hg.mul_left (z/4)).hasSum (fun n => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hz]
    have hz'' : z^(n+1) ≤ z := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hz (pow_le_one₀ hz hz')
    refine (mul_le_mul (coeff_bound ha (n+1)) hz'' (pow_nonneg hz _) (by positivity)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  · rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)]
    exact le_of_eq (by ring)

theorem range_bound {a z : ℝ} (ha : 1 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    2/3 ≤ F a z ∧ |F a z| ≤ 4/3 := by
  have h := abs_le.mp (remainder ha hz hz')
  rw [abs_le]
  constructor
  · linarith
  constructor <;> linarith

def dterm (a : ℝ) (n : ℕ) (z : ℝ) := coeff a n * ((n:ℝ) * z^(n-1))

def dF (a z : ℝ) := ∑' n, dterm a n z

def major (n : ℕ) := (n:ℝ) * (1/2:ℝ)^n

def bound := ∑' n, major n

lemma bound_nonneg : 0 ≤ bound := tsum_nonneg fun n => by unfold major; positivity

lemma major_sum : Summable major := by
  unfold major
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)

lemma derivative_major {a : ℝ} (ha : 1 ≤ a) (n : ℕ) (z : ℝ) (hz : z ∈ Ioo (-2:ℝ) 2) :
    ‖dterm a n z‖ ≤ major n := by
  rw [dterm,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_pow,major]
  have h : |z|^(n-1) ≤ (2:ℝ)^n :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hz).le _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  refine (mul_le_mul (coeff_bound ha n)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← mul_pow]
  norm_num

theorem derivative {a z : ℝ} (ha : 1 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasDerivAt (F a) (dF a z) z ∧ |dF a z| ≤ bound := by
  have h : z ∈ Ioo (-2:ℝ) 2 := ⟨by linarith,by linarith⟩
  constructor
  · apply hasDerivAt_tsum_of_isPreconnected (g := fun n z => coeff a n * z^n) (g' := dterm a)
        major_sum isOpen_Ioo isPreconnected_Ioo _ (derivative_major ha) h
        (summable ha (by rwa [abs_of_nonneg hz])) h
    intro n y _
    exact (hasDerivAt_pow n y).const_mul _
  · rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded major_sum.hasSum (fun n => derivative_major ha n z h)

end Polygon.Capacity.Bessel
