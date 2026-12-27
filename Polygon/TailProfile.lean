import Polygon.TailNormalizer
import Polygon.TailLines
import Polygon.TailField

/-! Construct the entire operator profile on the two lines.
Normalized perturbations need no independent estimates. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : Body} {J : F →L[ℂ] E} {e : ℕ → E} {b : HilbertBasis ℕ ℂ F}

def onLines (H : ℝ) (p : Bool × ℝ) := point H (velocity p.1) p.2

lemma continuous_lines (H : ℝ) : Continuous (onLines H) := by
  have hv : Continuous velocity := continuous_of_discreteTopology
  unfold onLines point
  fun_prop

def normalizedForm (R : Body) (b : HilbertBasis ℕ ℂ F) (J : F →L[ℂ] E)
    (X : Coeff (Operators F) E) (z : ℂ) :=
  scaledOp (normalizer R b z) X.1 - z • scaledOp (normalizer R b z) (gram J X.2)

lemma continuous_form (R : Body) (b : HilbertBasis ℕ ℂ F) (J : F →L[ℂ] E)
    (X : Coeff (Operators F) E) : Continuous (normalizedForm R b J X) := by
  have h := normalizer_cont R b
  exact (h.clm_comp (continuous_const.clm_comp h)).sub
    (continuous_id.smul (h.clm_comp (continuous_const.clm_comp h)))


def profile (he : Orthonormal ℂ e) (hι : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (H : ℝ) (X : Coeff (Operators F) E) : OpField F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (normalizedForm R b J X ∘ onLines H)
    ((continuous_form R b J X).comp (continuous_lines H)) (2 * ‖X‖)
    (fun p => scaled_perturb J _ _ (multiplier_adjoint (normalizer_eq R b (onLines H p)))
      (multiplier_bound (normalizer_eq R b _))
      (normalized_mass_bound he hι (normalizer_eq R b _)) X)

lemma profile_apply (he : Orthonormal ℂ e) (hι : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (H : ℝ) (X : Coeff (Operators F) E) (p : Bool × ℝ) :
    profile he hι H X p = normalizedForm R b J X (onLines H p) := rfl

def delta (he : Orthonormal ℂ e) (hι : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (H : ℝ) : Coeff (Operators F) E →ₗ[ℂ] OpField F where
  toFun := profile he hι H
  map_add' X Y := by
    apply BoundedContinuousFunction.ext
    intro p
    ext x
    simp [profile_apply,normalizedForm,scaled_apply,gram,smul_add]
    abel
  map_smul' c X := by
    apply BoundedContinuousFunction.ext
    intro p
    ext x
    simp [profile_apply,normalizedForm,scaled_apply,gram,smul_sub,smul_comm c]

end Polygon.Tail
