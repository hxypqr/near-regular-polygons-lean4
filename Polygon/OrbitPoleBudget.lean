import Polygon.OrbitCyclicArms

/-! # Pole-order budget for a one-parameter nesting of residues

A proper nonempty part of a cyclic permutation has at least one exit.
Count active internal edges at each stage of a binary merging process.
Maximal total pole order requires saturation at every step.
-/
noncomputable section
namespace Polygon.OrbitMark.Closing
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

def SingleRing (σ : ι ≃ ι) : Prop :=
  ∀ B : Finset ι, B.Nonempty → B ≠ univ → ∃ i ∈ B, σ i ∉ B

def internal (σ : ι ≃ ι) (E B : Finset ι) :=
  B.filter (fun i => i ∈ E ∧ σ i ∈ B)

lemma internal_bound {σ : ι ≃ ι} (h : SingleRing σ) (E B : Finset ι)
    (hb : B.Nonempty) (hne : B ≠ univ) :
    (internal σ E B).card + 1 ≤ B.card := by
  obtain ⟨i,hi,ho⟩ := h B hb hne
  apply card_lt_card
  refine ⟨filter_subset _ _,fun he => ?_⟩
  exact ho (mem_filter.mp (he hi)).2.2

structure MergeStage (σ : ι ≃ ι) (k : ℕ) (E : Finset ι) where
  parts : Finset (Finset ι)
  proper : ∀ B ∈ parts, B.Nonempty ∧ B ≠ univ
  count : parts.card + k = Fintype.card ι
  total : ∑ B ∈ parts, B.card = Fintype.card ι
  covered : ∀ i ∈ E, ∃ B ∈ parts, i ∈ B ∧ σ i ∈ B

namespace MergeStage
variable {σ : ι ≃ ι} {k : ℕ} {E : Finset ι} (T : MergeStage σ k E)

lemma sandwich (h : SingleRing σ) :
    E.card ≤ ∑ B ∈ T.parts, (internal σ E B).card ∧
    ∑ B ∈ T.parts, (internal σ E B).card ≤ k := by
  constructor
  · have he : E ⊆ T.parts.biUnion (internal σ E) := by
      intro i hi
      obtain ⟨B,hB,h₁,h₂⟩ := T.covered i hi
      exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨h₁,hi,h₂⟩⟩
    exact (card_le_card he).trans card_biUnion_le
  · have he : ∑ B ∈ T.parts, ((internal σ E B).card + 1) ≤ ∑ B ∈ T.parts, B.card :=
      sum_le_sum fun B hB => internal_bound h E B (T.proper B hB).1 (T.proper B hB).2
    rw [sum_add_distrib,T.total,← T.count] at he
    simp only [sum_const,smul_eq_mul,mul_one] at he
    omega

lemma exact_internal (h : SingleRing σ) (he : E.card = k) :
    ∀ B ∈ T.parts, (internal σ E B).card + 1 = B.card := by
  have hh := T.sandwich h
  have ht : ∑ B ∈ T.parts, ((internal σ E B).card + 1) = ∑ B ∈ T.parts, B.card := by
    rw [sum_add_distrib,T.total,← T.count]
    simp only [sum_const,smul_eq_mul,mul_one]
    omega
  intro B hB
  have hn (b) (hb : b ∈ T.parts) := internal_bound h E b (T.proper b hb).1 (T.proper b hb).2
  by_contra hne
  exact (sum_lt_sum hn ⟨B,hB,lt_of_le_of_ne (hn B hB) hne⟩).ne ht

end MergeStage

def poleBudget (m : ℕ) := (∑ k ∈ range m, k) + (m + 1)

def poleOrder (m : ℕ) (E : ℕ → Finset ι) :=
  (∑ k ∈ range m, (E k).card) + (E m).card

theorem pole_saturation {σ : ι ≃ ι} (h : SingleRing σ) {m : ℕ}
    (hm : Fintype.card ι = m+1) (E : ℕ → Finset ι)
    (T : ∀ k < m, MergeStage σ k (E k)) :
    poleOrder m E ≤ poleBudget m ∧
      (poleOrder m E = poleBudget m → E m = univ ∧ ∀ k, ∀ hk : k < m,
        (E k).card = k ∧ ∀ B ∈ (T k hk).parts, (internal σ (E k) B).card + 1 = B.card) := by
  have hl (k : ℕ) (hk : k ∈ range m) : (E k).card ≤ k := by
    obtain ⟨ha,hb⟩ := (T k (mem_range.mp hk)).sandwich h
    exact ha.trans hb
  have hs := sum_le_sum hl
  have hf : (E m).card ≤ m+1 := (card_le_univ (E m)).trans_eq hm
  refine ⟨Nat.add_le_add hs hf,fun he => ?_⟩
  unfold poleOrder poleBudget at he
  constructor
  · apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,hm]
    exact Nat.le_of_add_le_add_left (le_trans (Nat.add_le_add_right hs _) he.ge)
  intro k hk
  have he' : (E k).card = k := by
    by_contra hn
    have := sum_lt_sum hl ⟨k,mem_range.mpr hk,lt_of_le_of_ne (hl k (mem_range.mpr hk)) hn⟩
    omega
  exact ⟨he',(T k hk).exact_internal h he'⟩

end Polygon.OrbitMark.Closing
