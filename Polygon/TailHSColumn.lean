import Polygon.TailDiagonalNorm
import Polygon.TailHS

/-! # Hilbert-Schmidt matrices as columns in a fixed Hilbert space -/
noncomputable section
namespace Polygon.Tail
open scoped InnerProductSpace ENNReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ℕ ℂ F)

def slice (X : HS) (j : ℕ) : ↥(lp (fun _ : ℕ => ℂ) 2) := by
  refine ⟨fun i => X (i,j),memℓp_gen ?_⟩
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  exact (hs_hasSum X).summable.comp_injective (i:=fun i => (i,j))
    (fun _ _ h => congrArg Prod.fst h)

def col (X : HS) (j : ℕ) := b.repr.symm (slice X j)

lemma col_coeff (X : HS) (i j : ℕ) : ⟪b i,col b X j⟫_ℂ = X (i,j) := by
  rw [← b.repr_apply_apply,col,b.repr.apply_symm_apply]
  rfl

lemma coord_ext {x y : F} (h : ∀ i, ⟪b i,x⟫_ℂ = ⟪b i,y⟫_ℂ) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply,b.repr_apply_apply,h]

lemma col_add (X Y : HS) (j : ℕ) : col b (X+Y) j = col b X j + col b Y j := by
  apply coord_ext b
  intro i
  rw [inner_add_right,col_coeff,col_coeff,col_coeff]
  rfl

lemma col_smul (c : ℂ) (X : HS) (j : ℕ) : col b (c • X) j = c • col b X j := by
  apply coord_ext b
  intro i
  rw [inner_smul_right,col_coeff,col_coeff]
  rfl

lemma col_sum (X : HS) : HasSum (fun j => ‖col b X j‖ ^ 2) (‖X‖ ^ 2) := by
  have h : HasSum (fun p : ℕ × ℕ => ‖X p.swap‖ ^ 2) (‖X‖ ^ 2) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hs_hasSum X)
  apply h.prod_fiberwise
  intro j
  have he := (b.orthonormal.inner_products_summable (col b X j)).hasSum
  rw [parseval] at he
  simp only [col_coeff] at he
  exact he

lemma col_mass {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {e : ℕ → E} (R : Body) (he : Orthonormal ℂ e) (B : E →L[ℂ] E)
    (M : F →L[ℂ] F) (h : ∀ i j, ⟪b i,M (b j)⟫_ℂ = weighted R e B (i,j)) (j : ℕ) :
    col b (massCLM R he B) j = M (b j) := by
  apply coord_ext b
  intro i
  rw [col_coeff,h,massCLM_apply]

end Polygon.Tail
