import Polygon.TailMultiplier

/-! Diagonalization and norm bounds of the scaled mass term. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : Body} {J : F →L[ℂ] E} {e : ℕ → E} {b : HilbertBasis ℕ ℂ F} {z : ℂ}
    {S : F ≃L[ℂ] F}

lemma mass_mode (he : Orthonormal ℂ e) (h : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (hs : ∀ i, S (b i) = (multiplier R z i:ℂ) • b i) (i : ℕ) :
    scaledOp S (gram J 1) (b i) = (((eigen R i+‖z‖:ℝ):ℂ)⁻¹) • b i := by
  rw [scaled_apply,hs,map_smul,gram_basis he h,map_smul,map_smul,hs,smul_smul,smul_smul]
  congr 1
  have hn : (eigen R i:ℂ) ≠ 0 := by exact_mod_cast (eigen_gt R i).ne'
  rw [mul_right_comm,← sq,multiplier_sq]
  field_simp

lemma normalized_mass_bound (he : Orthonormal ℂ e) (h : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (hs : ∀ i, S (b i) = (multiplier R z i:ℂ) • b i) :
    ‖z‖ * ‖J.comp S.toContinuousLinearMap‖ ^ 2 ≤ 1 := by
  rw [sq,← norm_adjoint_comp_self]
  have heq : (adjoint (J.comp S.toContinuousLinearMap)).comp (J.comp S.toContinuousLinearMap) =
      scaledOp S (gram J 1) := by
    rw [gram_shift _ _ _ (multiplier_adjoint hs)]
    ext x
    simp [gram]
  rw [heq,← norm_smul]
  apply diagonal_norm b _ zero_le_one
  intro i
  have hp := eigen_gt R i
  refine ⟨z * ((eigen R i+‖z‖:ℝ):ℂ)⁻¹,?_,?_⟩
  · rw [smul_apply,mass_mode he h hs,smul_smul]
  · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left hp.le) (by positivity)

lemma unperturbed_mode (he : Orthonormal ℂ e) (h : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (hs : ∀ i, S (b i) = (multiplier R z i:ℂ) • b i) (i : ℕ) :
    (scaledOp S (1:Operators F) - z • scaledOp S (gram J 1)) (b i) =
      mode R i z • b i := by
  rw [sub_apply,smul_apply,mass_mode he h hs,scaled_apply,hs]
  change S ((multiplier R z i:ℂ) • b i) - _ = _
  rw [map_smul,hs,smul_smul,← sq,multiplier_sq,smul_smul,← sub_smul,mode]
  congr 1
  ring

end Polygon.Tail
