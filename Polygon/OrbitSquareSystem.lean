import Polygon.OrbitSquarePairs

/-! # Multiplicity of the square frequencies

The Hilbert basis from min-max is arbitrary inside a degenerate
eigenspace. The comparison does not choose any preferred
ordering or orientation of its vectors. -/
noncomputable section
namespace Polygon.Square
open Real Transfer Tail.Physical Module Submodule
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

structure System (R : Body) (B : HilbertBasis ℕ ℝ E) (I : E →L[ℝ] F) where
  energy : ∀ i v, ⟪B i,v⟫ = eigen R i * ⟪I (B i),I v⟫
  mode : ℕ → ℕ → E
  weak : ∀ m n v, ⟪mode m n,v⟫ = Frequency m n * ⟪I (mode m n),I v⟫
  ortho : ∀ {m n i j : ℕ}, 0 < m → 0 < n → 0 < i → 0 < j →
    ⟪I (mode m n),I (mode i j)⟫ = if m=i ∧ n=j then 1 else 0
  complete : ∀ v : E, (∀ m n : ℕ, 0 < m → 0 < n →
    ⟪I v,I (mode m n)⟫ = 0) → v = 0

namespace System
variable (D : System R B I) {m n i j : ℕ}
include D

lemma off (he : eigen R i ≠ Frequency m n) :
    ⟪I (B i),I (D.mode m n)⟫ = 0 ∧ ⟪B i,D.mode m n⟫ = 0 := by
  have h := D.weak m n (B i)
  rw [real_inner_comm, real_inner_comm (I (B i)), D.energy] at h
  have hz := (mul_eq_zero.mp ((sub_mul ..).trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr he)
  exact ⟨hz, by rw [D.energy, hz, mul_zero]⟩

lemma mode_nonzero (hm : 0 < m) (hn : 0 < n) : D.mode m n ≠ 0 := by
  intro h
  have ho := D.ortho hm hn hm hn
  simp [h] at ho

lemma exists_index (hm : 0 < m) (hn : 0 < n) : ∃ j, eigen R j = Frequency m n := by
  by_contra! h
  apply D.mode_nonzero hm hn
  apply B.repr.injective
  ext j
  simp [HilbertBasis.repr_apply_apply, (D.off (h j)).2]

lemma singleton (hi : ∀ j, eigen R j = Frequency m n → j = i) :
    D.mode m n = ⟪B i,D.mode m n⟫ • B i := by
  apply B.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, real_inner_smul_right,
    orthonormal_iff_ite.mp B.orthonormal]
  by_cases h : j = i
  · simp [h]
  · simp [h, (D.off (mt (hi j) h)).2]

lemma not_simple (hs : Selected m n) (i : ℕ)
    (hi : ∀ j, eigen R j = Frequency m n → j = i) : False := by
  obtain ⟨hm,hn,hne⟩ := hs.positive
  have hu := D.singleton hi
  have hv := D.singleton (i := i) (m := n) (n := m) (by rw [freq_swap]; exact hi)
  have h := D.weak m n (D.mode n m)
  rw [D.ortho hm hn hn hm, if_neg (fun h => hne h.1), mul_zero] at h
  rw [hu, hv, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp B.orthonormal, if_pos rfl, mul_one] at h
  rcases mul_eq_zero.mp h with h|h
  · exact D.mode_nonzero hm hn (hu.trans (by rw [h,zero_smul]))
  · exact D.mode_nonzero hn hm (hv.trans (by rw [h,zero_smul]))

end System
end Polygon.Square
