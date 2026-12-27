import Polygon.SharpPerimeterWeights

/-! # The first anisotropic term of the perimeter is nonzero -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

def expansion (n : ℕ) (z : ℂ) := length n ((1+turn n)*z)

def leading (n : ℕ) : ℝ :=
  -4*n*Ring.choose (1/2:ℝ) n * (2*Real.cos (π / (n:ℝ)))^n

variable {n : ℕ}

theorem leading_ne (hn : 3 ≤ n) : leading n ≠ 0 := by
  have hp := cosine_pos hn
  have hc : Ring.choose (1/2:ℝ) n ≠ 0 := by
    intro h
    apply falling_ne n
    rw [falling_choose,h,mul_zero]
  unfold leading
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hc)
    (pow_ne_zero _ hp.ne')

lemma expansion_analytic (n : ℕ) (z : ℂ) : AnalyticAt ℝ (expansion n z) 0 := by
  unfold expansion length
  apply ContDiffAt.analyticAt
  refine ContDiffAt.sum (f:=fun i => side (turn n ^ i * ((1+turn n)*z))) ?_
  exact fun i _ => (side_analytic _).contDiffAt

theorem nth_side_sum (hn : 3 ≤ n) :
    Wave.coeff (expansion n 1) n - Wave.coeff (expansion n (half n)) n = leading n := by
  have h (z : ℂ) : Wave.coeff (expansion n z) n =
      iteratedDeriv n (length n ((1+turn n)*z)) 0 / n.factorial := by
    rw [Wave.coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (expansion_analytic n z).contDiffAt (Set.left_mem_Icc.mpr zero_le_one)]
    rfl
  rw [h,h,mul_one,← sub_div]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,deriv_gap hn,turn_power hn,map_neg,map_pow,Complex.conj_ofReal,
    falling_choose,leading]
  push_cast
  have hp : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  ring

end Polygon.Sharp.Perimeter
