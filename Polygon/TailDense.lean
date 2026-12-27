import Polygon.Basic

/-! # Extending a relation between two dense families of functions

A pair of compatible norm bounds suffices. Neither injectivity of the
trial parametrizations nor completeness of the trial family is needed. -/
noncomputable section
namespace Polygon.Tail.Physical
open Topology

theorem extend_dense {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [AddCommGroup V] [Module ℝ V] (i : V →ₗ[ℝ] X) (j : V →ₗ[ℝ] Y)
    (hi : DenseRange i) (hj : DenseRange j) (A B : ℝ)
    (hf : ∀ u, ‖j u‖ ≤ A * ‖i u‖) (hg : ∀ u, ‖i u‖ ≤ B * ‖j u‖) :
    ∃ P : X ≃L[ℝ] Y, ∀ u, P (i u) = j u := by
  let f := j.extendOfNorm i
  let g := i.extendOfNorm j
  have h₁ (u : V) : f (i u) = j u := LinearMap.extendOfNorm_eq hi ⟨A,hf⟩ u
  have h₂ (u : V) : g (j u) = i u := LinearMap.extendOfNorm_eq hj ⟨B,hg⟩ u
  have hl : Function.LeftInverse g f := by
    have he : g ∘ f = id := hi.equalizer (g.continuous.comp f.continuous) continuous_id
      (by funext v; simp only [Function.comp_apply,h₁,h₂,id_eq])
    exact fun x => congrFun he x
  have hr : Function.RightInverse g f := by
    have he : f ∘ g = id := hj.equalizer (f.continuous.comp g.continuous) continuous_id
      (by funext v; simp only [Function.comp_apply,h₁,h₂,id_eq])
    exact fun y => congrFun he y
  exact ⟨{ toLinearMap := f.toLinearMap
           invFun := g
           left_inv := hl
           right_inv := hr
           continuous_toFun := f.continuous
           continuous_invFun := g.continuous },h₁⟩

end Polygon.Tail.Physical
