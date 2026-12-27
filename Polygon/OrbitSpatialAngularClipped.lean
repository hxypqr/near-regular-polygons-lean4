import Polygon.OrbitHexWaveSommerfeldMergeTrace
import Polygon.OrbitWordParamAngular

/-! # The two Hilbert–Schmidt estimates in the ambient wave space -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

abbrev Op := Operators Ambient
variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

lemma prod_bound (hr : 0 ≤ R) (hu : ∀ X ∈ u, ‖X‖ ≤ R) : ‖u.prod‖ ≤ R^u.length := by
  induction u with
  | nil =>
    rw [List.prod_nil,List.length_nil,pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  | cons a u ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hu _ (by simp))
      (ih (fun x hx => hu x (by simp [hx]))) (norm_nonneg _) hr)

theorem two_factors (b : HilbertBasis ι ℂ Ambient) (hA : Square A M) (hB : Square B M)
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hu : ∀ X ∈ u, ‖X‖ ≤ R) :
    ‖spatialTrace b (A :: B :: u).prod‖ ≤ R^u.length * M := by
  rw [List.prod_cons,List.prod_cons,hA.exchange (hB.right u.prod) b b]
  refine ((hB.sandwich hA u.prod).norm_le b).trans ?_
  rw [show (M+M)/2 = M by ring]
  exact mul_le_mul_of_nonneg_right (prod_bound hr hu) hm

theorem clipped (b : HilbertBasis ι ℂ Ambient) (hh : 0 < h) (hr : 0 ≤ R)
    (hl : u.length = m+1) (hm : 1 ≤ m)
    (hu : ∀ X ∈ u, ‖X‖ ≤ R*h^(angleExponent m) ∧
      Square X (R*h^(2 * angleExponent m - 1))) :
    ‖spatialTrace b u.prod‖ ≤ R^m * h^(target m) := by
  match u with
  | [] => simp at hl
  | [A] => simp at hl; omega
  | A :: B :: v =>
    simp only [List.length_cons] at hl
    have hm' : m = v.length + 1 := by omega
    refine (two_factors b (hu A (by simp)).2 (hu B (by simp)).2 (by positivity)
      (by positivity) (fun x hx => (hu x (by simp [hx])).1)).trans (le_of_eq ?_)
    rw [mul_pow,← Real.rpow_mul_natCast hh.le,mul_mul_mul_comm,← Real.rpow_add hh]
    subst m
    rw [pow_succ]
    congr 2
    unfold angleExponent target
    push_cast
    field_simp
    ring

end Polygon.Transfer.NormalForm.Sectors.Angular

