import Polygon.OrbitTransferObserved

/-! A finite cluster test is determined by its first scalar Taylor
coefficients. The factors from the heat normalization are recorded here. -/
noncomputable section
namespace Polygon
namespace Transfer
open Wave Real Filter Topology Finset Module Asymptotics
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {roots : ℕ → E → ℝ} {e : ℕ → ℝ}

def heatTest (t y : ℝ) := 4 * π * t * exp (-t*y)

lemma exp_derivatives (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ',Real.deriv_exp]
    exact ih

def signed (n m : ℕ) (roots : ℕ → E → ℝ) (e : ℕ → ℝ)
    (L : Dual ℝ (E → ℝ)) (b : ℝ) (j : ℕ) :=
  (-1:ℝ)^j / j.factorial * moments n m roots e L b j

lemma observed_heat (L : Dual ℝ (E → ℝ)) (hm : LinearMotion m roots e)
    {F : E → ℝ} (hs : ContDiffAt ℝ (n:ℕ) F 0) (t : ℝ)
    (he : ∀ᶠ x in 𝓝 (0:E), F x = ∑ i ∈ range m, heatTest t (roots i x)) :
    L (jet n F) = (4 * π * t) * ∑ b ∈ (range m).image e,
      packet (signed n m roots e L) n b t := by
  rw [observed L hm hs (φ := heatTest t) (fun _ _ => by unfold heatTest; fun_prop) he,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [packet,HeatSpan.poly,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [coeff,show heatTest t = (fun y => 4*π*t*exp (-t*y)) from rfl,
    iteratedDeriv_const_mul _ (show ContDiffAt ℝ (j:ℕ) (fun x => exp (-t*x)) b by fun_prop),
    iteratedDeriv_comp_const_mul (show ContDiff ℝ (j:ℕ) Real.exp by fun_prop),exp_derivatives]
  simp only [smul_eq_mul,signed]
  rw [show -t*b = -(b*t) by ring,neg_eq_neg_one_mul t,mul_pow]
  ring

end Transfer
end Polygon
