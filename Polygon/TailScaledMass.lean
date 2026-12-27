import Polygon.TailScale

/-! Uniform bound for the normalized mass term. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def gram (J : F →L[ℂ] E) (B : Operators E) : Operators F :=
  (adjoint J).comp (B.comp J)

lemma gram_norm (J : F →L[ℂ] E) (B : Operators E) :
    ‖gram J B‖ ≤ ‖J‖ ^ 2 * ‖B‖ := by
  unfold gram
  refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
    (opNorm_comp_le _ _) (norm_nonneg _)).trans ?_)
  rw [adjoint.norm_map]
  exact le_of_eq (by ring)

lemma gram_shift (J : F →L[ℂ] E) (B : Operators E) (S : F ≃L[ℂ] F)
    (hs : adjoint S.toContinuousLinearMap = S.toContinuousLinearMap) :
    scaledOp S (gram J B) = gram (J.comp S.toContinuousLinearMap) B := by
  ext x
  simp [gram,scaled_apply,adjoint_comp,hs]

lemma scaled_perturb (J : F →L[ℂ] E) (z : ℂ) (S : F ≃L[ℂ] F)
    (hs : adjoint S.toContinuousLinearMap = S.toContinuousLinearMap)
    (hS : ‖S.toContinuousLinearMap‖ ≤ 1)
    (hj : ‖z‖ * ‖J.comp S.toContinuousLinearMap‖ ^ 2 ≤ 1)
    (P : Coeff (Operators F) E) :
    ‖scaledOp S P.1 - z • scaledOp S (gram J P.2)‖ ≤ 2 * ‖P‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,gram_shift J _ _ hs]
  have h := mul_le_mul_of_nonneg_left (gram_norm (J.comp S.toContinuousLinearMap) P.2)
    (norm_nonneg z)
  rw [← mul_assoc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  rw [one_mul] at h'
  rw [two_mul,Prod.norm_def]
  exact add_le_add ((scaled_bound _ _ hS).trans (le_max_left _ _))
    (h'.trans (le_max_right _ _))

end Polygon.Tail
