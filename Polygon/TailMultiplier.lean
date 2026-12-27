import Polygon.TailGram

/-! Spectral normalization on the reference energy basis. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : Body} {J : F →L[ℂ] E} {e : ℕ → E} {b : HilbertBasis ℕ ℂ F} {z : ℂ}

lemma gram_basis (he : Orthonormal ℂ e) (h : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (i : ℕ) : gram J 1 (b i) = ((eigen R i:ℂ)⁻¹) • b i := by
  apply coord_ext b
  intro j
  change ⟪b j,gramCLM J 1 (b i)⟫_ℂ = _
  rw [gram_matrix R J b e h,weighted,inner_smul_right]
  change (invRoot R j:ℂ) * ⟪e j,e i⟫_ℂ * (invRoot R i:ℂ) = _
  rw [orthonormal_iff_ite.mp he,orthonormal_iff_ite.mp b.orthonormal]
  split
  · rename_i hj
    subst j
    rw [mul_one,mul_one,← sq,← Complex.ofReal_pow,invRoot,inv_pow,
      Real.sq_sqrt (eigen_nonneg _ _),Complex.ofReal_inv]
  · simp

def multiplier (R : Body) (z : ℂ) (i : ℕ) :=
  Real.sqrt (eigen R i / (eigen R i + ‖z‖))

lemma multiplier_sq (R : Body) (z : ℂ) (i : ℕ) :
    (multiplier R z i:ℂ)^2 = eigen R i / ((eigen R i + ‖z‖:ℝ):ℂ) := by
  have hn := eigen_nonneg R i
  rw [← Complex.ofReal_pow,multiplier,Real.sq_sqrt (by positivity),Complex.ofReal_div]

variable {S : F ≃L[ℂ] F}

lemma eigen_gt (R : Body) (i : ℕ) : 0 < eigen R i :=
  (first_positive R).trans_le (eigen_ordered _ (Nat.zero_le _))

lemma multiplier_bound (hs : ∀ i, S (b i) = (multiplier R z i:ℂ) • b i) :
    ‖S.toContinuousLinearMap‖ ≤ 1 := by
  refine diagonal_norm b _ zero_le_one (fun i => ⟨_,hs i,?_⟩)
  rw [Complex.norm_real,multiplier,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hp := eigen_gt R i
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one,?_⟩
  rw [one_pow]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)

lemma multiplier_adjoint (hs : ∀ i, S (b i) = (multiplier R z i:ℂ) • b i) :
    adjoint S.toContinuousLinearMap = S.toContinuousLinearMap := by
  ext x
  apply coord_ext b
  intro j
  rw [adjoint_inner_right]
  change ⟪S (b j),x⟫_ℂ = ⟪b j,S x⟫_ℂ
  rw [hs,inner_smul_left,Complex.conj_ofReal]
  have hu := b.tsum_inner_mul_inner (adjoint S.toContinuousLinearMap (b j)) x
  simp only [adjoint_inner_left,ContinuousLinearEquiv.coe_coe,hs,inner_smul_right] at hu
  rw [← hu,tsum_eq_single j]
  · simp [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  intro i hi
  rw [b.orthonormal.2 (Ne.symm hi),mul_zero,zero_mul]

end Polygon.Tail
