import Polygon.Basic

/-! # Polynomial dependence under arbitrary linear observations -/

noncomputable section
namespace Polygon.HeatSample

def Thin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) (d : ℕ) : Prop :=
  ∀ L : Fin d → E →L[ℝ] ℝ, ∃ p : MvPolynomial (Fin d) ℝ, p ≠ 0 ∧
    ∀ v ∈ S, MvPolynomial.eval (fun i => L i v) p = 0

end Polygon.HeatSample
