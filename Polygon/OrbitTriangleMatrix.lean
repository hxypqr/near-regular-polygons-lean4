import Polygon.OrbitLowTriangle
import Polygon.TriangleCalculus

/-! # The triangular area, perimeter and corner rows span the row space

Evaluate a potential relation at the scaling direction and at the
second and third variations of the isosceles arc. Eliminating the first
two unknowns gives the classical nonzero factor 9√3 − 5π.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Low
open Real Module

private theorem triangular_factor :
    3 * √3 / (2 * π) - 1 + 1 / 6 ≠ 0 := by
  intro h
  have e : 9*√3 - 5*π = 0 := by
    field_simp at h
    linarith
  have hn := Triangle.determinant_neg
  rw [Triangle.determinant_eq,e,mul_zero,zero_div] at hn
  exact lt_irrefl _ hn

theorem triangle_span_test {ι : Type} [Fintype ι] (hr : finrank ℝ (Row ι) = 3)
    {L A C : Row ι} {u v w : ι → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h1 : L u = 3) (h2 : A u = 2*a) (h3 : C u = 0)
    (h4 : L v = 3/4) (h5 : A v = -a) (h6 : C v = c)
    (h7 : L w = -3/8) (h8 : A w = 0) (h9 : C w = c*(3*√3/(2*π)-1)) :
    Submodule.span ℝ ({L,A,C} : Set (Row ι)) = ⊤ := by
  have hi : LinearIndependent ℝ ![L,A,C] := by
    rw [Fintype.linearIndependent_iff]
    intro b hb i
    rw [Fin.sum_univ_three] at hb
    have hu := DFunLike.congr_fun hb u
    have hv := DFunLike.congr_fun hb v
    have hw := DFunLike.congr_fun hb w
    simp [h1,h2,h3,h4,h5,h6,h7,h8,h9] at hu hv hw
    have hz : b 2 * c * (3 * √3 / (2 * π) - 1 + 1 / 6) = 0 := by
      linear_combination hw + (1 / 6) * hv + (1 / 12) * hu
    have hC := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right triangular_factor)).resolve_right hc.ne'
    rw [hC] at hv
    have hL : b 0 = 0 := by linarith
    have hA : b 1 = 0 := (mul_eq_zero.mp (show b 1 * a = 0 by linarith)).resolve_right ha.ne'
    fin_cases i <;> assumption
  have ht := hi.span_eq_top_of_card_eq_finrank ((Fintype.card_fin 3).trans hr.symm)
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] using ht

end OrbitFactor.Low
end Polygon
