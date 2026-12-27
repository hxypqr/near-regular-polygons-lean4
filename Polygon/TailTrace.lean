import Polygon.TailHS

/-! Complex bilinear trace pairing on matrices with square-summable entries. -/
noncomputable section
namespace Polygon.Tail
open scoped InnerProductSpace ComplexConjugate

def reflect (X : HS) : HS := by
  refine ⟨fun p => conj (X p.swap),hs_mem ?_⟩
  simpa only [Complex.norm_conj] using (hs_hasSum X).summable.prod_symm

lemma reflect_apply (X : HS) (p : ℕ × ℕ) : reflect X p = conj (X p.swap) := rfl

lemma reflect_norm (X : HS) : ‖reflect X‖ = ‖X‖ := by
  have he := (hs_hasSum (reflect X)).tsum_eq
  simp only [reflect_apply,Complex.norm_conj] at he
  have he' := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p => ‖X p‖ ^ 2)
  have h : ‖reflect X‖ ^ 2 = ‖X‖ ^ 2 := he.symm.trans (he'.trans (hs_hasSum X).tsum_eq)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def transposeMap : HS →ₗ⋆[ℂ] HS where
  toFun := reflect
  map_add' X Y := by
    apply lp.ext
    funext p
    simp only [reflect_apply,lp.coeFn_add,Pi.add_apply,map_add]
  map_smul' c X := by
    apply lp.ext
    funext p
    simp only [reflect_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,map_mul]

def transposeCLM : HS →L⋆[ℂ] HS :=
  transposeMap.mkContinuous 1 (by intro X; rw [one_mul]; exact (reflect_norm X).le)

def tracePair : HS →L[ℂ] HS →L[ℂ] ℂ := (innerSL ℂ).comp transposeCLM

lemma tracePair_bound (X Y : HS) : ‖tracePair X Y‖ ≤ ‖X‖ * ‖Y‖ :=
  (norm_inner_le_norm (reflect X) Y).trans (by rw [reflect_norm])

lemma tracePair_norm : ‖tracePair‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) (tracePair_bound X)

lemma tracePair_sum (X Y : HS) : HasSum (fun p => X p.swap * Y p) (tracePair X Y) := by
  have h := lp.hasSum_inner (𝕜:=ℂ) (reflect X) Y
  refine h.congr_fun ?_
  intro p
  symm
  change Y p * conj (conj (X p.swap)) = X p.swap * Y p
  rw [starRingEnd_self_apply,mul_comm]

end Polygon.Tail
