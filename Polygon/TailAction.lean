import Polygon.TailHSColumn

/-! The left action of a bounded operator on Hilbert-Schmidt matrices. -/
noncomputable section
namespace Polygon.Tail
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (b : HilbertBasis ℕ ℂ F)

def leftEntry (T : F →L[ℂ] F) (X : HS) (p : ℕ × ℕ) :=
  ⟪b p.1,T (col b X p.2)⟫_ℂ

lemma left_sum (T : F →L[ℂ] F) (X : HS) :
    Summable (fun p => ‖leftEntry b T X p‖ ^ 2) ∧
    ∑' p, ‖leftEntry b T X p‖ ^ 2 ≤ (‖T‖ * ‖X‖)^2 := by
  let f := fun p : ℕ × ℕ => ‖leftEntry b T X p.swap‖ ^ 2
  have he (j : ℕ) : ∑' i, f (j,i) = ‖T (col b X j)‖ ^ 2 := parseval b (T (col b X j))
  have hl (j : ℕ) : ∑' i, f (j,i) ≤ ‖T‖ ^ 2 * ‖col b X j‖ ^ 2 := by
    rw [he,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
  have ht := (col_sum b X).summable.mul_left (‖T‖ ^ 2)
  have hrow := Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hl ht
  have hs : Summable f := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun j => b.orthonormal.inner_products_summable (T (col b X j)),hrow⟩
  refine ⟨hs.prod_symm,?_⟩
  have hswap := (Equiv.prodComm ℕ ℕ).tsum_eq f
  refine hswap.le.trans ?_
  rw [hs.tsum_prod,mul_pow,← (col_sum b X).tsum_eq,← tsum_mul_left]
  exact hrow.tsum_le_tsum hl ht

def applyLeft (T : F →L[ℂ] F) (X : HS) : HS :=
  ⟨leftEntry b T X,hs_mem (left_sum b T X).1⟩

lemma left_apply (T : F →L[ℂ] F) (X : HS) (p : ℕ × ℕ) :
    applyLeft b T X p = ⟪b p.1,T (col b X p.2)⟫_ℂ := rfl

lemma left_bound (T : F →L[ℂ] F) (X : HS) : ‖applyLeft b T X‖ ≤ ‖T‖ * ‖X‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (hs_hasSum _).tsum_eq]
  exact (left_sum b T X).2

def leftLinear : (F →L[ℂ] F) →ₗ[ℂ] HS →ₗ[ℂ] HS where
  toFun T :=
    { toFun := applyLeft b T
      map_add' := by
        intro X Y
        apply lp.ext
        funext p
        simp only [left_apply,col_add,map_add,inner_add_right,lp.coeFn_add,Pi.add_apply]
      map_smul' := by
        intro c X
        apply lp.ext
        funext p
        simp only [left_apply,col_smul,map_smul,inner_smul_right,lp.coeFn_smul,Pi.smul_apply,
          smul_eq_mul,RingHom.id_apply] }
  map_add' := by
    intro T S
    apply LinearMap.ext
    intro X
    change applyLeft b (T+S) X = applyLeft b T X + applyLeft b S X
    apply lp.ext
    funext p
    simp [left_apply]
  map_smul' := by
    intro c T
    apply LinearMap.ext
    intro X
    change applyLeft b (c • T) X = c • applyLeft b T X
    apply lp.ext
    funext p
    simp [left_apply]

def leftCLM : (F →L[ℂ] F) →L[ℂ] HS →L[ℂ] HS :=
  (leftLinear b).mkContinuous₂ 1 (by
    intro T X
    rw [one_mul]
    exact left_bound b T X)

end Polygon.Tail
