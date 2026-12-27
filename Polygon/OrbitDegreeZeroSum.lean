import Mathlib

/-! # Crossing zero-sum subcollections

A zero-sum-free list in a group of order n has length at most n−1.
At equality all its entries coincide. A longer zero-sum list of nonzero
weights has two proper zero-sum subcollections that are neither equal nor
complementary. They give the three transfers used in the dihedral bound.
-/

noncomputable section
namespace Polygon
namespace Dihedral
open Finset

variable {I A : Type} [DecidableEq I] [AddCommGroup A] [DecidableEq A]
    {w : I → A} {s t : Finset I}

def sums (w : I → A) (s : Finset I) : Finset A :=
  s.powerset.image (fun t => ∑ j ∈ t, w j)

def Free (w : I → A) (s : Finset I) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∑ j ∈ t, w j ≠ 0

omit [DecidableEq I] in
theorem sum_mem (w : I → A) (h : t ⊆ s) : ∑ j ∈ t, w j ∈ sums w s :=
  mem_image.mpr ⟨t,mem_powerset.mpr h,rfl⟩

omit [DecidableEq I] in
theorem zero_mem (w : I → A) (s : Finset I) : 0 ∈ sums w s := by
  simpa only [sum_empty] using sum_mem w (empty_subset s)

theorem grow (hf : Free w s) {i : I} (hi : i ∈ s) :
    (sums w (s.erase i)).card + 1 ≤ (sums w s).card := by
  let f := fun a => w i + a
  have h0 : 0 ∉ (sums w (s.erase i)).image f := by
    intro h
    obtain ⟨a,ha,ha'⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    have hu' := mem_powerset.mp hu
    apply hf (insert i u) (insert_subset hi (hu'.trans (erase_subset _ _))) (insert_nonempty _ _)
    rw [sum_insert (fun h => notMem_erase i s (hu' h))]
    exact ha'
  have hs : insert 0 ((sums w (s.erase i)).image f) ⊆ sums w s := by
    apply insert_subset (zero_mem _ _)
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hu' := mem_powerset.mp hu
    have hm := sum_mem w (insert_subset hi (hu'.trans (erase_subset _ _)))
    rw [sum_insert (fun h => notMem_erase i s (hu' h))] at hm
    exact hm
  have h := card_le_card hs
  rw [card_insert_of_notMem h0,card_image_of_injective _ (add_right_injective _)] at h
  exact h

theorem growth (hf : Free w s) (ht : t ⊆ s) :
    (sums w t).card + s.card ≤ (sums w s).card + t.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : t = s
    · subst t;exact le_rfl
    obtain ⟨i,hi,hit⟩ := exists_mem_notMem_of_card_lt_card
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩))
    have ht' : t ⊆ s.erase i := fun _ hx =>
      mem_erase.mpr ⟨fun h => hit (h ▸ hx),ht hx⟩
    have h := ih _ (erase_ssubset hi)
      (fun u hu => hf u (hu.trans (erase_subset _ _))) ht'
    rw [card_erase_of_mem hi] at h
    have hg := grow hf hi
    omega

variable [Fintype A]

theorem shorter (hf : Free w s) : s.card < Fintype.card A := by
  have h := growth hf (empty_subset _)
  rw [card_empty,add_zero] at h
  have hp := card_pos.mpr (show (sums w ∅).Nonempty from ⟨_,zero_mem _ _⟩)
  have hh := card_le_univ (sums w s)
  omega

theorem rigid (hf : Free w s) (hs : Fintype.card A ≤ s.card + 1)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) : w i = w j := by
  by_contra h
  have hij : i ≠ j := fun he => h (congrArg w he)
  have h₁ : w i ≠ 0 := by simpa using hf {i} (by simpa) (singleton_nonempty _)
  have h₂ : w j ≠ 0 := by simpa using hf {j} (by simpa) (singleton_nonempty _)
  have hu : ({i,j}:Finset I) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have h₃ : w i + w j ≠ 0 := by simpa [hij] using hf _ hu (insert_nonempty _ _)
  have hg := growth hf hu
  have hc : 4 ≤ (sums w {i,j}).card := by
    have hl : ({w i+w j,w i,w j,0}:Finset A) ⊆ sums w {i,j} := by
      apply insert_subset
      · simpa [hij] using sum_mem w (Subset.rfl : ({i,j}:Finset I) ⊆ {i,j})
      apply insert_subset
      · simpa using sum_mem w (show ({i}:Finset I) ⊆ {i,j} by simp)
      apply insert_subset
      · simpa using sum_mem w (show ({j}:Finset I) ⊆ {i,j} by simp)
      exact singleton_subset_iff.mpr (zero_mem _ _)
    have he : ({w i+w j,w i,w j,0}:Finset A).card = 4 := by
      rw [card_insert_of_notMem (by simp [h₁,h₂,h₃]),
        card_insert_of_notMem (by simp [h,h₁]),card_pair h₂]
    exact he.symm.le.trans (card_le_card hl)
  rw [card_pair hij] at hg
  have hb := card_le_univ (sums w s)
  omega

def Split (w : I → A) (s t : Finset I) : Prop :=
  t ⊆ s ∧ t.Nonempty ∧ (s \ t).Nonempty ∧ ∑ i ∈ t, w i = 0

theorem one_split (hl : Fintype.card A < s.card) : ∃ t, Split w s t := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hl)
  have h : ¬Free w (s.erase i) := by
    intro hf
    have hs := shorter hf
    rw [card_erase_of_mem hi] at hs
    omega
  unfold Free at h
  push Not at h
  obtain ⟨t,ht,hne,he⟩ := h
  exact ⟨t,ht.trans (erase_subset _ _),hne,
    ⟨i,mem_sdiff.mpr ⟨hi,fun h => notMem_erase i s (ht h)⟩⟩,he⟩

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem many (hw : ∀ i ∈ s, w i ≠ 0) (ht : t ⊆ s)
    (hne : t.Nonempty) (he : ∑ i ∈ t, w i = 0) : 1 < t.card := by
  have hp := card_pos.mpr hne
  by_contra! h
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : t.card = 1)
  exact hw i (ht (mem_singleton_self _)) (by simpa using he)

theorem crossing (hl : Fintype.card A < s.card) (hw : ∀ i ∈ s, w i ≠ 0)
    (hz : ∑ i ∈ s, w i = 0) :
    ∃ t u, Split w s t ∧ Split w s u ∧ u ≠ t ∧ u ≠ s \ t := by
  obtain ⟨t,ht,hne,hnc,he⟩ := one_split (w:=w) hl
  refine ⟨t,?_⟩
  by_contra! h
  have hu (u) (hs : Split w s u) : u ≠ t → u = s \ t :=
    h u ⟨ht,hne,hnc,he⟩ hs
  have ht' := many hw ht hne he
  have htc := many hw (sdiff_subset : s \ t ⊆ s) hnc (by rw [sum_sdiff_eq_sub ht,hz,he,sub_zero])
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hb⟩ := hnc
  obtain ⟨i,hi,hia⟩ := exists_mem_ne ht' a
  obtain ⟨j,hj,hjb⟩ := exists_mem_ne htc b
  have hj' := mem_sdiff.mp hj
  have hb' := mem_sdiff.mp hb
  have hij : j ≠ i := fun h => hj'.2 (h.symm ▸ hi)
  let r := (s.erase i).erase j
  have hs : r ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have hf : Free w r := by
    intro u hsub hn hz'
    have h₁ : i ∉ u := fun h => notMem_erase i s (mem_erase.mp (hsub h)).2
    have h₂ : j ∉ u := fun h => notMem_erase j _ (hsub h)
    have hu' : Split w s u :=
      ⟨hsub.trans hs,hn,⟨i,mem_sdiff.mpr ⟨ht hi,h₁⟩⟩,hz'⟩
    have e := hu u hu' (fun h => h₁ (h.symm ▸ hi))
    exact h₂ (e.symm ▸ hj)
  have hr : Fintype.card A ≤ r.card + 1 := by
    unfold r
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij,hj'.1⟩),card_erase_of_mem (ht hi)]
    omega
  have hab : w a = w b := rigid hf hr
    (mem_erase.mpr ⟨fun h => hj'.2 (h ▸ ha),mem_erase.mpr ⟨Ne.symm hia,ht ha⟩⟩)
    (mem_erase.mpr ⟨Ne.symm hjb,mem_erase.mpr ⟨fun h => hb'.2 (h.symm ▸ hi),hb'.1⟩⟩)
  let u := insert b (t.erase a)
  have hu' : Split w s u := by
    refine ⟨insert_subset hb'.1 ((erase_subset _ _).trans ht),insert_nonempty _ _,
      ⟨j,mem_sdiff.mpr ⟨hj'.1,?_⟩⟩,?_⟩
    · exact fun h => (mem_insert.mp h).elim hjb (fun h => hj'.2 (mem_erase.mp h).2)
    · unfold u
      rw [sum_insert (fun h => hb'.2 (mem_erase.mp h).2),← hab,add_sum_erase _ _ ha,he]
  have hu₁ : u ≠ t := fun h => hb'.2 (h ▸ mem_insert_self b (t.erase a))
  have hu₂ : i ∈ u := mem_insert_of_mem (mem_erase.mpr ⟨hia,hi⟩)
  exact (mem_sdiff.mp ((hu _ hu' hu₁) ▸ hu₂ : i ∈ s \ t)).2 hi

def invert (w : I → A) (t : Finset I) (i : I) : A := if i ∈ t then -w i else w i

omit [Fintype A] [DecidableEq A] in
theorem Split.invert_sum (h : Split w s t) (hz : ∑ i ∈ s, w i = 0) :
    ∑ i ∈ s, invert w t i = 0 := by
  rw [← sum_sdiff h.1]
  have he : ∑ i ∈ s \ t, invert w t i = ∑ i ∈ s \ t, w i :=
    sum_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2
  have ht : ∑ i ∈ t, invert w t i = ∑ i ∈ t, -w i :=
    sum_congr rfl fun _ hi => if_pos hi
  rw [he,ht,sum_neg_distrib,sum_sdiff_eq_sub h.1,h.2.2.2,hz]
  simp

omit [Fintype A] [DecidableEq A] in
theorem Split.change {u : Finset I} (ht : Split w s t) (hu : Split w s u)
    (hne : u ≠ t) (hnc : u ≠ s \ t) :
    Split (invert w t) s (symmDiff t u) := by
  have ht' := ht.1
  have hu' := hu.1
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    exact (mem_symmDiff.mp hi).elim (fun h => ht' h.1) (fun h => hu' h.1)
  · by_contra hn
    apply hne
    ext i
    by_cases h : i ∈ t
    · exact iff_of_true (by
        by_contra hi
        exact hn ⟨i,mem_symmDiff.mpr (Or.inl ⟨h,hi⟩)⟩) h
    · exact iff_of_false (fun hi => hn ⟨i,mem_symmDiff.mpr (Or.inr ⟨hi,h⟩)⟩) h
  · rw [sdiff_nonempty]
    intro hs
    apply hnc
    ext i
    simp only [mem_sdiff]
    constructor
    · intro hi
      exact ⟨hu' hi,fun h => (mem_symmDiff.mp (hs (hu' hi))).elim
        (fun he => he.2 hi) (fun he => he.2 h)⟩
    · rintro ⟨hi,h⟩
      exact (mem_symmDiff.mp (hs hi)).elim (fun he => (h he.1).elim) (fun he => he.1)
  · have hd : Disjoint (t \ u) (u \ t) :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    have ha : ∑ i ∈ t \ u, invert w t i = ∑ i ∈ t \ u, -w i :=
      sum_congr rfl fun _ hi => if_pos (mem_sdiff.mp hi).1
    have hb : ∑ i ∈ u \ t, invert w t i = ∑ i ∈ u \ t, w i :=
      sum_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2
    have hs (a b : Finset I) :
        ∑ i ∈ a \ b, w i = (∑ i ∈ a, w i) - ∑ i ∈ a ∩ b, w i := by
      apply eq_sub_of_add_eq
      rw [← sum_union (disjoint_left.mpr (fun _ hi hj =>
        (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)),sdiff_union_inter]
    rw [Finset.symmDiff_def,sum_union hd,ha,hb,sum_neg_distrib,hs,hs,inter_comm u t,
      ht.2.2.2,hu.2.2.2,neg_add_cancel]

end Dihedral
end Polygon
