import Polygon.OrbitSquareFormsBase

/-! Uniform operator estimate for symmetric divergence-form coefficients. -/

noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical
open scoped RealInnerProductSpace

namespace Bundle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def assemble (X Y I : E →L[ℝ] M) (A B D W : M →L[ℝ] M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (A.comp X) X +
  ((innerSL ℝ).bilinearComp (B.comp X) Y + (innerSL ℝ).bilinearComp (B.comp Y) X) +
  (innerSL ℝ).bilinearComp (D.comp Y) Y +
  (innerSL ℝ).bilinearComp (W.comp I) I

lemma assemble_apply (X Y I : E →L[ℝ] M) (A B D W : M →L[ℝ] M) (F G : E) :
    assemble X Y I A B D W F G =
      ⟪A (X F),X G⟫ + (⟪B (X F),Y G⟫ + ⟪B (Y F),X G⟫) +
      ⟪D (Y F),Y G⟫ + ⟪W (I F),I G⟫ := rfl

theorem bound (X Y I : E →L[ℝ] M) (A B D W : M →L[ℝ] M) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ F, ‖X F‖ ≤ ‖F‖) (hy : ∀ F, ‖Y F‖ ≤ ‖F‖)
    (ha : ∀ F, ‖A F‖ ≤ C * ‖F‖) (hb : ∀ F, ‖B F‖ ≤ C * ‖F‖)
    (hd : ∀ F, ‖D F‖ ≤ C * ‖F‖) (hw : ∀ F, ‖W F‖ ≤ C * ‖F‖) :
    ‖assemble X Y I A B D W‖ ≤ C * (4 + ‖I‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro F G
  have h {T : M →L[ℝ] M} (ht : ∀ v, ‖T v‖ ≤ C * ‖v‖)
      {p q : M} (hp : ‖p‖ ≤ ‖F‖) (hq : ‖q‖ ≤ ‖G‖) :
      ‖⟪T p,q⟫‖ ≤ C * ‖F‖ * ‖G‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul
      ((ht p).trans (mul_le_mul_of_nonneg_left hp hC)) hq (norm_nonneg _) (by positivity))
  have hw' : ‖⟪W (I F),I G⟫‖ ≤ C * (‖I‖*‖F‖) * (‖I‖*‖G‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul
      ((hw _).trans (mul_le_mul_of_nonneg_left (I.le_opNorm F) hC)) (I.le_opNorm G)
      (norm_nonneg _) (by positivity))
  rw [assemble_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h ha (hx F) (hx G))
        ((norm_add_le _ _).trans (add_le_add (h hb (hx F) (hy G)) (h hb (hy F) (hx G))))))
      (h hd (hy F) (hy G)))) hw').trans ?_)
  exact le_of_eq (by ring)

def bilinNorm (A : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := ‖A‖

theorem pointwise (A : E →L[ℝ] E →L[ℝ] ℝ) (F G : E) :
    |A F G| ≤ bilinNorm A * ‖F‖ * ‖G‖ := by
  rw [← Real.norm_eq_abs]
  exact ((A F).le_opNorm G).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm F) (norm_nonneg _))

end Bundle

variable {R : Body} {w₁ w₂ w₃ w₄ : Plane → ℝ}

def formNorm (R : Body) (A : H R →L[ℝ] H R →L[ℝ] ℝ) : ℝ :=
  @Bundle.bilinNorm (H R) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace A

theorem formNorm_apply (A : H R →L[ℝ] H R →L[ℝ] ℝ) (F G : H R) :
    |A F G| ≤ formNorm R A * ‖F‖ * ‖G‖ :=
  @Bundle.pointwise (H R) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace A F G

def squareForm (R : Body) (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts) :
    H R →L[ℝ] H R →L[ℝ] ℝ :=
  @Bundle.assemble (H R) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    (projectX R) (projectY R) (embed R)
    (squareMultiplier h₁) (squareMultiplier h₂) (squareMultiplier h₃) (squareMultiplier h₄)

set_option synthInstance.maxHeartbeats 120000 in
theorem squareForm_bound (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ p ∈ R.pts, |w₁ p| ≤ C)
    (hb : ∀ p ∈ R.pts, |w₂ p| ≤ C) (hd : ∀ p ∈ R.pts, |w₃ p| ≤ C)
    (hw : ∀ p ∈ R.pts, |w₄ p| ≤ C) :
    formNorm R (squareForm R h₁ h₂ h₃ h₄) ≤ C * (4 + ‖embed R‖ ^ 2) :=
  @Bundle.bound (H R) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    (projectX R) (projectY R) (embed R) _ _ _ _ C hC projectX_bound projectY_bound
    (squareMultiplier_bound h₁ hC ha) (squareMultiplier_bound h₂ hC hb)
    (squareMultiplier_bound h₃ hC hd) (squareMultiplier_bound h₄ hC hw)

end Polygon.Square.Domain
