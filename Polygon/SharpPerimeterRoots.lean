import Polygon.SharpAnalytic
import Polygon.SharpMode

/-! # The two length contributions at the first nonconstant weight -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

def half (n : ℕ) := Complex.exp (↑(π / (n:ℝ)) * Complex.I)
def turn (n : ℕ) := half n ^ 2

variable {n : ℕ}

lemma half_unit (n : ℕ) : ‖half n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma half_power (hn : 3 ≤ n) : half n ^ n = -1 := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [half,←Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    show (n:ℂ) * (π / (n:ℂ) * Complex.I) = π * Complex.I by field_simp,Complex.exp_pi_mul_I]

lemma turn_primitive (hn : 3 ≤ n) : IsPrimitiveRoot (turn n) n := by
  rw [turn,half,←Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Nat.cast_ofNat,show (2:ℂ)*(π/n*Complex.I) = 2*π*Complex.I/n by ring]
  exact Complex.isPrimitiveRoot_exp n (by omega)

lemma turn_cos (n : ℕ) :
    1 + turn n = (↑(2*Real.cos (π / (n:ℝ))):ℂ) * half n := by
  let z : ℂ := ↑(π / (n:ℝ))*Complex.I
  have hc : (↑(2*Real.cos (π / (n:ℝ))):ℂ) = Complex.exp z + Complex.exp (-z) := by
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.cos]
    unfold z
    ring
  rw [hc,Complex.exp_neg,turn]
  change 1 + Complex.exp z ^ 2 = (Complex.exp z + (Complex.exp z)⁻¹) * Complex.exp z
  rw [add_mul,inv_mul_cancel₀ (Complex.exp_ne_zero _),sq,add_comm]

lemma cosine_pos (hn : 3 ≤ n) : 0 < 2*Real.cos (π / (n:ℝ)) := by
  have h : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by
    have : 0 < π / (n:ℝ) := by positivity
    linarith [Real.pi_pos],div_lt_div_of_pos_left Real.pi_pos (by norm_num) h⟩)

lemma turn_power (hn : 3 ≤ n) :
    (1 + turn n)^n = -((↑(2*Real.cos (π / (n:ℝ))):ℂ)^n) := by
  rw [turn_cos,mul_pow,half_power hn,mul_neg_one]

lemma mixed_sum (hn : 3 ≤ n) (u : ℂ) (k l : ℕ) (hk : k < n) (hl : l < n) :
    (∑ i ∈ range n, (turn n^i * u)^k * (conj (turn n^i * u))^l) =
    ∑ i ∈ range n, (turn n^i * (u*half n))^k * (conj (turn n^i * (u*half n)))^l := by
  let ζ := turn n
  have he := turn_primitive hn
  have h (w : ℂ) : (∑ i ∈ range n, (ζ^i*w)^k * (conj (ζ^i*w))^l) =
      (w^k * (conj w)^l) * ∑ i ∈ range n, (ζ^k * (conj ζ)^l)^i := by
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [map_mul,map_pow,mul_pow,mul_pow,mul_pow,pow_right_comm ζ j k,
      pow_right_comm (conj ζ) j l]
    ring
  rw [h,h]
  by_cases hd : k = l
  · subst l
    rw [←mul_pow u,←mul_pow (u*half n),Complex.mul_conj u,Complex.mul_conj (u*half n),Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,norm_mul,half_unit,mul_one]
  have hne : ζ^k * (conj ζ)^l ≠ 1 := by
    intro eq
    have hunit : conj ζ * ζ = 1 := by
      rw [Complex.conj_mul',show ‖ζ‖ = 1 from he.norm'_eq_one (by omega)]
      simp
    have ha := congrArg (· * ζ^l) eq
    rw [mul_assoc,←mul_pow,hunit,one_pow,mul_one,one_mul] at ha
    exact hd (he.pow_inj hk hl ha)
  have hp : (ζ^k * (conj ζ)^l)^n = 1 := by
    rw [mul_pow,pow_right_comm ζ k n,pow_right_comm (conj ζ) l,←map_pow,
      show ζ^n = 1 from he.pow_eq_one]
    simp
  rw [geom_sum_eq hne,hp,sub_self,zero_div,mul_zero,mul_zero]

end Polygon.Sharp.Perimeter
