import Polygon.SharpPerimeterRoots
import Polygon.SharpPerimeterSide

/-! # Cancellation of all mixed terms at order n -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

def length (n : ℕ) (u : ℂ) (s : ℝ) :=
  ∑ i ∈ range n, side (turn n ^ i * u) s

def term (n j : ℕ) (u : ℂ) : ℂ :=
  ((n.choose j : ℂ) * falling j * falling (n-j)) *
    ∑ i ∈ range n, (turn n^i*u)^j * (conj (turn n^i*u))^(n-j)

lemma length_deriv (n : ℕ) (u : ℂ) :
    Complex.ofReal (iteratedDeriv n (length n u) 0) = ∑ j ∈ range (n+1), term n j u := by
  unfold length
  rw [iteratedDeriv_fun_sum (f:=fun i => side (turn n^i * u))
    (fun i _ => (side_analytic _).contDiffAt),Complex.ofReal_sum]
  simp only [side_deriv]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [term,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

variable {n : ℕ}

lemma term_top (hn : 3 ≤ n) (u : ℂ) :
    term n n u = (n:ℂ)*falling n*u^n := by
  have h (i : ℕ) : (turn n ^ i * u)^n = u^n := by
    rw [mul_pow,pow_right_comm,(turn_primitive hn).pow_eq_one,one_pow,one_mul]
  have hz : falling 0 = 1 := by simp [falling]
  simp only [term,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,hz,Complex.ofReal_one,
    mul_one,pow_zero,h,sum_const,card_range,nsmul_eq_mul]
  ring

lemma term_zero (hn : 3 ≤ n) (u : ℂ) :
    term n 0 u = (n:ℂ)*falling n*conj (u^n) := by
  have h (i : ℕ) : conj (turn n ^ i * u)^n = conj (u^n) := by
    rw [←map_pow,mul_pow,pow_right_comm,(turn_primitive hn).pow_eq_one,one_pow,one_mul]
  have hz : falling 0 = 1 := by simp [falling]
  simp only [term,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,hz,Complex.ofReal_one,
    pow_zero,h,sum_const,card_range,nsmul_eq_mul]
  ring

lemma deriv_gap (hn : 3 ≤ n) (u : ℂ) :
    Complex.ofReal (iteratedDeriv n (length n u) 0 - iteratedDeriv n (length n (u*half n)) 0) =
    2*n*falling n*(u^n+conj (u^n)) := by
  have h (v : ℂ) : ∑ j ∈ range (n+1), term n j v =
      term n 0 v + (∑ j ∈ range (n-1), term n (j+1) v) + term n n v := by
    have hh := sum_range_succ' (fun j => term n j v) (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    rw [sum_range_succ,hh,add_comm (term n 0 v)]
  have he : (∑ j ∈ range (n-1), term n (j+1) u) =
      ∑ j ∈ range (n-1), term n (j+1) (u*half n) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [term,term,mixed_sum hn u (j+1) (n-(j+1)) (by omega) (by omega)]
  rw [Complex.ofReal_sub,length_deriv,length_deriv,h,h,he,term_zero hn,term_top hn,
    term_zero hn,term_top hn,mul_pow u,half_power hn,mul_neg_one,map_neg]
  ring

end Polygon.Sharp.Perimeter
