import Polygon.OrbitHexWaveLaunch

/-! Route classification using only uniqueness of continuation of a
visible launched ray. Cyclic order is fixed by putting the second
short length in the middle, in either orientation. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Transfer OrbitMark

set_option maxHeartbeats 3000000 in
lemma close_triangle : ∀ g h k : Physical.Group, perm g 1 = perm h 1 →
    perm h 2 = perm k 2 → perm k 0 = perm g 0 → h = g ∧ k = g := by
  decide +kernel

/-- The local geometric inputs for an arbitrary finite collection of
critical circuits. No upper bound or isolation assertion is imposed. -/
structure Routes (j : Fin 12) where
  pool : Finset (Circuit 6 3)
  length : ∀ D ∈ pool, totalLength D.legs 0 = baseLength (trials j)
  anchored : ∀ D ∈ pool, (D.legs 1).length 0 = segment j 1
  enters : ∀ D ∈ pool, ∀ i, Enters (D.legs i)
  placed_mem : ∀ o g, placed (trials_pos j) o g ∈ pool
  reverse_mem : ∀ D ∈ pool, backwards D ∈ pool
  continuation : ∀ D ∈ pool, ∀ E ∈ pool, ∀ i k, Launch (D.legs i) (E.legs k) →
    D.legs i = E.legs k

namespace Routes
variable {j : Fin 12} (U : Routes j)

lemma family_mem (k : Fin 48) : (family (trials_pos j)).circuits k ∈ U.pool := by
  change oriented _ _ _ ∈ U.pool
  unfold oriented
  dsimp only
  split
  · exact U.reverse_mem _ (U.placed_mem _ _)
  · exact U.placed_mem _ _

lemma each_leg {D : Circuit 6 3} (hD : D ∈ U.pool) (i : Fin 3)
    (hl : (D.legs i).length 0 = segment j i) :
    ∃ (o : Bool) (g : Physical.Group), D.legs i = Physical.place g (legs (trials_pos j) o i) := by
  obtain ⟨o,g,hg⟩ := identify_launch j i (U.enters D hD i) hl
  exact ⟨o,g,U.continuation _ hD _ (U.placed_mem o g) i i hg⟩

lemma forward {D : Circuit 6 3} (hD : D ∈ U.pool)
    (hl : ∀ i, (D.legs i).length 0 = segment j i) :
    ∃ o g, D = placed (trials_pos j) o g := by
  obtain ⟨u,g,h0⟩ := U.each_leg hD 0 (hl 0)
  obtain ⟨v,t,h1⟩ := U.each_leg hD 1 (hl 1)
  obtain ⟨o,w,h2⟩ := U.each_leg hD 2 (hl 2)
  have he : (D.legs 0).finish = (D.legs 1).start := D.joins 1
  have hf : (D.legs 1).finish = (D.legs 2).start := D.joins 2
  have hh : (D.legs 2).finish = (D.legs 0).start := D.joins 0
  rw [h0,h1] at he
  rw [h1,h2] at hf
  rw [h2,h0] at hh
  obtain ⟨ht,hw⟩ := close_triangle g t w he hf hh
  subst t w
  refine ⟨o,g,circuit_ext ?_⟩
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

lemma order {D : Circuit 6 3} (hD : D ∈ U.pool) :
    (∀ i, (D.legs i).length 0 = segment j i) ∨
      (∀ i, ((backwards D).legs i).length 0 = segment j i) := by
  obtain ⟨_,⟨e,he,_⟩,hinj,_⟩ := legs_forced j D.legs (U.length D hD) (by simp)
  have h1 : e 1 = 1 := hinj ((he 1).trans (U.anchored D hD).symm)
  have hd (i : Fin 3) : i ≠ 1 → e i ≠ 1 := fun h hi => h (e.injective (hi.trans h1.symm))
  have hb (i : Fin 3) : ((backwards D).legs i).length = (D.legs (-i-1)).length :=
    rev_length _
  rcases (show e 0 = 0 ∨ e 0 = 2 by have := hd 0 (by decide); omega) with h0|h0
  · have h2 : e 2 = 2 := by
      have := hd 2 (by decide)
      have h : e 2 ≠ 0 := fun H => (by decide : (2:Fin 3) ≠ 0) (e.injective (H.trans h0.symm))
      omega
    left
    have h (i : Fin 3) : e i = i := by fin_cases i <;> first | exact h0 | exact h1 | exact h2
    exact fun i => by simpa only [h] using he i
  · have h2 : e 2 = 0 := by
      have := hd 2 (by decide)
      have h : e 2 ≠ 2 := fun H => (by decide : (2:Fin 3) ≠ 0) (e.injective (H.trans h0.symm))
      omega
    right
    have h (i : Fin 3) : e i = -i-1 := by fin_cases i <;> first | exact h0 | exact h1 | exact h2
    intro i
    rw [hb,← h]
    exact he i

theorem exhaustive {D : Circuit 6 3} (hD : D ∈ U.pool) :
    ∃! k, (family (trials_pos j)).circuits k = D := by
  suffices h : ∃ k, (family (trials_pos j)).circuits k = D by
    obtain ⟨k,hk⟩ := h
    exact ⟨k,hk,fun t ht => Physical.distinct _ (ht.trans hk.symm)⟩
  rcases U.order hD with hh|hh
  · obtain ⟨o,g,he⟩ := U.forward hD hh
    refine ⟨order48.symm (o,direction.symm (g,false)),?_⟩
    rw [family_eq,he,oriented,Equiv.apply_symm_apply]
    rfl
  · obtain ⟨o,g,he⟩ := U.forward (U.reverse_mem _ hD) hh
    refine ⟨order48.symm (o,direction.symm (g,true)),?_⟩
    rw [family_eq,oriented,Equiv.apply_symm_apply]
    change backwards (placed (trials_pos j) o g) = D
    rw [← he,backwards_twice]

theorem sum_eq {E : Type} [AddCommMonoid E] (f : Circuit 6 3 → E) :
    ∑ D ∈ U.pool, f D = ∑ k, f ((family (trials_pos j)).circuits k) := by
  symm
  exact Finset.sum_bij' (fun k _ => (family (trials_pos j)).circuits k)
    (fun D hD => (U.exhaustive hD).exists.choose) (fun k _ => U.family_mem k)
    (fun _ _ => Finset.mem_univ _) (fun k _ =>
      Physical.distinct _ (U.exhaustive (U.family_mem k)).exists.choose_spec)
    (fun _ hD => (U.exhaustive hD).exists.choose_spec) (fun _ _ => rfl)

end Routes
end Polygon.Hexagon.Packet
