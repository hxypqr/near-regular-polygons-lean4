import Polygon.TailDiagonal

/-! Operator norm bound from the action on an orthonormal basis. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma parseval (b : HilbertBasis ℕ ℂ E) (x : E) :
    ∑' i, ‖⟪b i,x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  have he := lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (b.repr x)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] at he
  exact he.symm

lemma diagonal_norm (b : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ∃ c : ℂ, T (b i) = c • b i ∧ ‖c‖ ≤ M) :
    ‖T‖ ≤ M := by
  choose c hc hb using h
  have he (i) (x : E) : ⟪b i,T x⟫_ℂ = c i * ⟪b i,x⟫_ℂ := by
    have hu := b.tsum_inner_mul_inner (adjoint T (b i)) x
    simp only [adjoint_inner_left,hc,inner_smul_right] at hu
    rw [← hu,tsum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
    intro j hj
    rw [b.orthonormal.2 (Ne.symm hj),mul_zero,zero_mul]
  apply T.opNorm_le_bound hM
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← parseval b (T x),← parseval b x,← tsum_mul_left]
  refine (b.orthonormal.inner_products_summable (T x)).tsum_le_tsum
    (fun i => ?_) ((b.orthonormal.inner_products_summable x).mul_left _)
  rw [he,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb i) _) (sq_nonneg _)

end Polygon.Tail
