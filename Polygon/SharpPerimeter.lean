import Polygon.SharpPerimeterCoefficient
import Polygon.SharpPerimeterDirection

/-! # Explicit nonzero order-n difference for actual marked polygon perimeters -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

open OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body}

theorem perimeter_formula (hn : 3 ≤ n) (hR : Regular n R) (z : ℂ) :
    perimeter ∘ path hn hR (direction hn z) =ᶠ[𝓝 0] expansion n z := by
  have ht : Tendsto (fun s : ℝ => s • direction hn z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s • direction hn z) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (Tail.Fan.perimeter_sum hn hR)] with s hs
  rw [Function.comp_apply,path,hs,expansion,length,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => direction_side hn z s i

theorem perimeter_coefficient (hn : 3 ≤ n) (hR : Regular n R) :
    Wave.coeff (perimeter ∘ path hn hR (direction hn 1)) n -
      Wave.coeff (perimeter ∘ path hn hR (direction hn (half n))) n =
    -4*n*Ring.choose (1/2:ℝ) n * (2*Real.cos (π / (n:ℝ)))^n := by
  have hc (z : ℂ) :
      Wave.coeff (perimeter ∘ path hn hR (direction hn z)) n = Wave.coeff (expansion n z) n := by
    rw [Wave.coeff,Wave.coeff,iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc zero_lt_one) (Tail.Fan.perimeter_arc hn hR _).contDiffAt
      (Set.left_mem_Icc.mpr zero_le_one),iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc zero_lt_one) (expansion_analytic n z).contDiffAt
      (Set.left_mem_Icc.mpr zero_le_one),(perimeter_formula hn hR z).iteratedDeriv_eq]
  rw [hc,hc]
  exact nth_side_sum hn

theorem perimeter_distinguishes (hn : 3 ≤ n) (hR : Regular n R) :
    Wave.coeff (perimeter ∘ path hn hR (direction hn 1)) n ≠
      Wave.coeff (perimeter ∘ path hn hR (direction hn (half n))) n := by
  rw [← sub_ne_zero,perimeter_coefficient]
  exact leading_ne hn

end Polygon.Sharp.Perimeter
