import Polygon.TailScaledMass

/-! The mass matrix of a compact embedding with the reference
singular vectors. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def gramLinear (J : F →L[ℂ] E) : Operators E →ₗ[ℂ] Operators F where
  toFun := gram J
  map_add' := by intro B C;ext x;simp [gram]
  map_smul' := by intro c B;ext x;simp [gram]

def gramCLM (J : F →L[ℂ] E) : Operators E →L[ℂ] Operators F :=
  (gramLinear J).mkContinuous _ (gram_norm J)

lemma gram_matrix (R : Body) (J : F →L[ℂ] E) (b : HilbertBasis ℕ ℂ F)
    (e : ℕ → E) (h : ∀ i, J (b i) = (invRoot R i:ℂ) • e i) (B : Operators E) (i j : ℕ) :
    ⟪b i,gramCLM J B (b j)⟫_ℂ = weighted R e B (i,j) := by
  change ⟪b i,adjoint J (B (J (b j)))⟫_ℂ = _
  rw [adjoint_inner_right,h,h,map_smul,inner_smul_left,inner_smul_right]
  simp only [weighted,Complex.conj_ofReal]
  ring

end Polygon.Tail
