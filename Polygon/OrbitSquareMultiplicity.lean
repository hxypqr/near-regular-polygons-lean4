import Polygon.OrbitSquareSystem

/-! # Identification of the physical two-dimensional subspace -/
noncomputable section
namespace Polygon.Square.System
open Real Transfer Tail.Physical Module Submodule
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable (D : System R B I) {m n i : ℕ}
include D

lemma resolution (hs : Selected m n) (hi : eigen R i = Frequency m n) :
    B i =
      ⟪I (B i), I (D.mode m n)⟫ • D.mode m n +
      ⟪I (B i), I (D.mode n m)⟫ • D.mode n m := by
  obtain ⟨hm,hn,hne⟩ := hs.positive
  apply sub_eq_zero.mp
  apply D.complete
  intro k l hk hl
  rw [map_sub, map_add, map_smul, map_smul, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, D.ortho hm hn hk hl, D.ortho hn hm hk hl]
  by_cases he : Frequency k l = Frequency m n
  · rcases hs.isolated hk hl he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hne,hne.symm]
  · have h₁ : ¬(m = k ∧ n = l) := by
      rintro ⟨rfl,rfl⟩
      exact he rfl
    have h₂ : ¬(n = k ∧ m = l) := by
      rintro ⟨rfl,rfl⟩
      exact he (freq_swap ..)
    have h₃ : eigen R i ≠ Frequency k l := by rw [hi]; exact Ne.symm he
    rw [if_neg h₁, if_neg h₂, (D.off h₃).1]
    simp

lemma not_triple (hs : Selected m n) (hi : eigen R i = Frequency m n)
    (ht : eigen R (i+2) = Frequency m n) : False := by
  classical
  let f : Fin 3 → ℕ := fun a => i + a.val
  let W := span ℝ ({D.mode m n, D.mode n m} : Set E)
  have hle : span ℝ (Set.range (B ∘ f)) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    have ha : eigen R (f a) = Frequency m n := by
      apply le_antisymm
      · exact (eigen_ordered R (show f a ≤ i+2 by unfold f; omega)).trans_eq ht
      · exact hi.symm.trans_le (eigen_ordered R (show i ≤ f a from Nat.le_add_right ..))
    exact mem_span_pair.mpr ⟨_,_,(D.resolution hs ha).symm⟩
  have hli := B.orthonormal.linearIndependent.comp f (by
    intro a c h
    exact Fin.ext (Nat.add_left_cancel h))
  haveI : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton (D.mode n m)).insert (D.mode m n))
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hdim
  have hmax : finrank ℝ W ≤ 2 := by
    apply (finrank_span_le_card _).trans
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le ..).trans (by simp)
  omega

theorem doublet (hs : Selected m n) : ∃ i, eigen R i = Frequency m n ∧ Doublet R i := by
  classical
  have hex := D.exists_index hs.positive.1 hs.positive.2.1
  let i := Nat.find hex
  have hi : eigen R i = Frequency m n := Nat.find_spec hex
  have low (j : ℕ) (h : eigen R j = Frequency m n) : i ≤ j := Nat.find_min' hex h
  have hnext : eigen R (i+1) = Frequency m n := by
    by_contra h
    apply D.not_simple hs i
    intro j hj
    have := low j hj
    by_contra hne
    exact h (le_antisymm ((eigen_ordered R (show i+1 ≤ j by omega)).trans_eq hj)
      (hi.symm.trans_le (eigen_ordered R (by omega))))
  refine ⟨i,hi,fun j => ?_⟩
  rw [hi]
  constructor
  · intro hj
    have := low j hj
    by_contra hne
    exact D.not_triple hs hi (le_antisymm ((eigen_ordered R (show i+2 ≤ j by omega)).trans_eq hj)
      (hi.symm.trans_le (eigen_ordered R (by omega))))
  · rintro (rfl|rfl)
    · exact hi
    · exact hnext

end Polygon.Square.System
