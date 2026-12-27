import Polygon.TailHSColumn

/-! Bounded diagonal operators in a countable Hilbert basis. -/
noncomputable section
namespace Polygon.Tail
open scoped InnerProductSpace ENNReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ℕ ℂ F)

lemma diagonal_exists (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ i, ‖c i‖ ≤ M) :
    ∃ T : F →L[ℂ] F, ∀ i, T (b i) = c i • b i := by
  let a (x : F) (i : ℕ) := c i * ⟪b i,x⟫_ℂ
  have hs (x : F) : HasSum (fun i => M^2 * ‖⟪b i,x⟫_ℂ‖ ^ 2) (M^2 * ‖x‖^2) :=
    (show HasSum (fun i => ‖⟪b i,x⟫_ℂ‖ ^ 2) (‖x‖^2) by
      rw [← parseval b x];exact (b.orthonormal.inner_products_summable x).hasSum).mul_left _
  have hl (x : F) (i : ℕ) : ‖a x i‖^2 ≤ M^2 * ‖⟪b i,x⟫_ℂ‖^2 := by
    unfold a
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)
  have ha (x : F) := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hl x) (hs x).summable
  let f (x : F) := b.repr.symm ⟨a x,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using ha x)⟩
  have hf (x : F) (i : ℕ) : ⟪b i,f x⟫_ℂ = a x i := by
    rw [← b.repr_apply_apply]
    unfold f
    rw [b.repr.apply_symm_apply]
  let L : F →ₗ[ℂ] F :=
    { toFun := f
      map_add' := by
        intro x y
        apply coord_ext b
        intro i
        rw [inner_add_right,hf,hf,hf]
        simp [a,mul_add]
      map_smul' := by
        intro r x
        apply coord_ext b
        intro i
        rw [inner_smul_right,hf,hf]
        simp only [a,inner_smul_right,RingHom.id_apply]
        ring }
  have hn (x : F) : ‖L x‖ ≤ M * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    change ‖f x‖ ^ 2 ≤ _
    rw [← parseval b,mul_pow,← (hs x).tsum_eq]
    simp only [hf]
    exact (ha x).tsum_le_tsum (hl x) (hs x).summable
  refine ⟨L.mkContinuous M hn,fun i => ?_⟩
  change f (b i) = _
  apply coord_ext b
  intro j
  rw [hf,inner_smul_right]
  by_cases h : j = i
  · subst j; rfl
  simp [a,b.orthonormal.2 h]

end Polygon.Tail
