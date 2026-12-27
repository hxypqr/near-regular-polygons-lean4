import Polygon.OrbitDegreeFourier
import Polygon.OrbitDegreeZeroSum
import Polygon.OrbitDegreeComplex

/-! # Decomposition of dihedral transfers beyond degree n

For every proper zero-sum subcollection t, multiplying the two shorter
transfers gives the sum of the original one and the one reflected on t.
Two noncomplementary choices t,u give a third relation by reflecting
on their symmetric difference. Adding two relations and subtracting the
third isolates twice the desired transfer.
-/

noncomputable section
namespace Polygon
namespace Dihedral
open Finset Module DihedralGroup

variable {I V : Type} [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [NeZero n] (ρ : DihedralGroup n →* (V →ₗ[ℝ] V))

def mon (L : I → Form V) (s : Finset I) (x : V) : ℂ := ∏ i ∈ s, L i x

def pair (L : I → Form V) (s : Finset I) (x : V) :=
  mon L s x + mon L s (ρ (sr 0) x)

def flip (L : I → Form V) (t : Finset I) (i : I) :=
  if i ∈ t then mirror ρ (L i) else L i

variable {s t u : Finset I} {L : I → Form V} {w : I → ZMod n}

omit [NeZero n] in
theorem flip_change (L : I → Form V) (t u : Finset I) :
    flip ρ (flip ρ L t) (symmDiff t u) = flip ρ L u := by
  ext i : 1
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;>
    simp [flip,mem_symmDiff,ht,hu,mirror_twice]

theorem flip_cyclic (h : ∀ i, Cyclic ρ (w i) (L i)) (t : Finset I) (i : I) :
    Cyclic ρ (invert w t i) (flip ρ L t i) := by
  by_cases hi : i ∈ t
  · simpa only [invert,flip,if_pos hi] using mirror_cyclic ρ (h i)
  · simpa only [invert,flip,if_neg hi] using h i

omit [NeZero n] in
theorem flip_mon (L : I → Form V) (ht : t ⊆ s) (x : V) :
    mon (flip ρ L t) s x = mon L (s \ t) x * mon L t (ρ (sr 0) x) := by
  unfold mon
  rw [← prod_sdiff ht]
  exact congrArg₂ (·*·)
    (prod_congr rfl fun i hi => by rw [flip,if_neg (mem_sdiff.mp hi).2])
    (prod_congr rfl fun i hi => by rw [flip,if_pos hi];rfl)

omit [NeZero n] in
theorem pair_split (L : I → Form V) (ht : t ⊆ s) :
    pair ρ L s + pair ρ (flip ρ L t) s = pair ρ L (s \ t) * pair ρ L t := by
  funext x
  have hm (y) : mon L s y = mon L (s \ t) y * mon L t y := (prod_sdiff ht).symm
  have hr : ρ (sr 0) (ρ (sr 0) x) = x := by
    rw [← Module.End.mul_apply,← map_mul,sr_mul_sr,sub_self,r_zero,map_one,Module.End.one_apply]
  simp only [Pi.add_apply,Pi.mul_apply,pair,flip_mon ρ _ ht,hm,hr]
  ring

variable (S : Subalgebra ℝ (V → ℝ))

theorem induction (hf : Fixed ρ)
    (hb : ∀ (t : Finset I) (v : I → ZMod n) (M : I → Form V), t.card ≤ n →
      (∀ i, Cyclic ρ (v i) (M i)) → ∑ i ∈ t, v i = 0 → pair ρ M t ∈ extend S)
    (h : ∀ i, Cyclic ρ (w i) (L i)) (hz : ∑ i ∈ s, w i = 0) :
    pair ρ L s ∈ extend S := by
  induction s using Finset.strongInductionOn generalizing L w with
  | _ s ih =>
    by_cases hs : s.card ≤ n
    · exact hb s w L hs h hz
    have step {v : I → ZMod n} {M : I → Form V} {t : Finset I}
        (hm : ∀ i, Cyclic ρ (v i) (M i)) (he : ∑ i ∈ s, v i = 0)
        (ht : Split v s t) :
        pair ρ M s + pair ρ (flip ρ M t) s ∈ extend S := by
      rw [pair_split ρ M ht.1]
      have ht' : t ⊂ s := ⟨ht.1,sdiff_nonempty.mp ht.2.2.1⟩
      have htc : s \ t ⊂ s := by
        obtain ⟨i,hi⟩ := ht.2.1
        exact ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' (ht.1 hi))).2 hi⟩
      exact (extend S).mul_mem
        (ih _ htc hm (by rw [sum_sdiff_eq_sub ht.1,ht.2.2.2,he,sub_zero]))
        (ih _ ht' hm ht.2.2.2)
    by_cases h₀ : ∃ i ∈ s, w i = 0
    · obtain ⟨i,hi,hi'⟩ := h₀
      have hh : Cyclic ρ 0 (L i) := hi' ▸ h i
      have hflip : flip ρ L {i} = L := by
        funext j
        by_cases hj : j = i
        · subst j;simp [flip,fixed_form ρ hf hh]
        · simp [flip,hj]
      have hne : (s \ {i}).Nonempty := by
        rw [← card_pos,card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton]
        have := NeZero.pos n
        omega
      have ht : Split w s {i} :=
        ⟨singleton_subset_iff.mpr hi,singleton_nonempty _,hne,by simpa using hi'⟩
      have ha := step h hz ht
      rw [hflip] at ha
      exact triangle S ha ha ha
    push Not at h₀
    obtain ⟨t,u,ht,hu,hne,hnc⟩ := crossing (by rw [ZMod.card];omega) h₀ hz
    have hc := step (flip_cyclic ρ h t) (ht.invert_sum hz) (ht.change hu hne hnc)
    rw [flip_change] at hc
    exact triangle S (step h hz ht) (step h hz hu) hc

end Dihedral
end Polygon
