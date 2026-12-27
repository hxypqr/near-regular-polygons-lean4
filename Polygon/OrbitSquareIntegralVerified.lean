import Polygon.OrbitSquareIntegralDirect
import Polygon.OrbitSquareIntegralFirst
import Polygon.SquareVerified

/-! The direct energy terms evaluated on the actual modes agree with
the coefficients used to certify the finite perturbation matrix. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
variable {m n i j : ℕ}

lemma sc_overlap (ho : Odd (m+n)) : sc m n = freq m * overlap m n := by
  have hn : n%2 ≠ m%2 := by rw [Nat.odd_iff] at ho; omega
  have he := diff_ne (show n ≠ m by omega)
  rw [sc_explicit hn, freq, overlap]
  field_simp

lemma xxsc_overlap (ho : Odd (m+n)) :
    xxsc m n = freq m * weightedOverlap m n := by
  have hn : n ≠ m := by rw [Nat.odd_iff] at ho; omega
  have he := diff_ne hn
  rw [xxsc_eval hn, sc_overlap ho, weightedOverlap, gap_expr]
  unfold freq overlap
  field_simp
  ring

lemma integral_overlap (hm : 0 < m) (ho : Odd (m+n)) :
    (∫ x in Icc (0:ℝ) 1, cos (m*π*x) * sin (n*π*x)) = overlap m n := by
  have he := sc_overlap ho
  unfold sc slope at he
  simp_rw [mul_assoc (freq m)] at he
  rw [integral_const_mul] at he
  exact mul_left_cancel₀ (show freq m ≠ 0 by unfold freq; positivity) he

lemma integral_weightedOverlap (hm : 0 < m) (ho : Odd (m+n)) :
    (∫ x in Icc (0:ℝ) 1, (x-1/2)^2 * (cos (m*π*x) * sin (n*π*x))) =
      weightedOverlap m n := by
  have he := xxsc_overlap ho
  unfold xxsc slope at he
  simp_rw [mul_assoc (freq m), mul_left_comm (center _ ^ 2) (freq m)] at he
  rw [integral_const_mul] at he
  exact mul_left_cancel₀ (show freq m ≠ 0 by unfold freq; positivity) he

end Polygon.Square.Sine

namespace Polygon.Square.Domain
open Tail.Physical MeasureTheory Set Real Sine
variable {R : Body} {m n : ℕ}

theorem direct_diag (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    direct 1 0 (mode hR m n) (mode hR m n) = directDiag m n := by
  rw [direct_x hR hm hn, directDiag]
  ring

theorem direct_mixed (hR : Regular 4 R) (ho : Odd (m+n)) :
    mixed (mode hR m n) (mode hR n m) = directMixed m n := by
  have ho' : Odd (n+m) := by rwa [add_comm]
  rw [mixed_moments hR, xxsc_overlap ho, sc_overlap ho, xxsc_overlap ho', sc_overlap ho',
    directMixed]
  unfold freq
  ring

theorem mixed_explicit (hR : Regular 4 R) (hmn : m < n) (ho : Odd (m+n)) :
    mixed (mode hR m n) (mode hR n m) =
      shearTerm (mode hR m n) (mode hR n m) *
        (-2 + 1/π^2 * (32*energy m n/((n:ℝ)^2-m^2)^2)) := by
  rw [direct_mixed hR ho, D₀ hR ho, direct_mixed_eq hmn]

end Polygon.Square.Domain
