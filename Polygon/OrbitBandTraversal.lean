import Polygon.OrbitBandSegment

/-! # The three remaining directed edges after two compressions -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r d f : ℕ} [NeZero r]
    {O : Order n r (Fin m)} {U T : Finset (Fin m)} {a b c e z : Fin m}

theorem Segment.exit (H : O.Segment U d a b) (hz : z ∉ U) :
    ∃ i ∉ U, O.cyclic.pos b + 1 = O.cyclic.pos i := by
  by_contra! he
  have hstep (i : Fin m) (hi : i ∈ U) (j : Fin m) (hj : O.cyclic.pos i + 1 = O.cyclic.pos j) :
      j ∈ U := by
    by_contra hn
    have h := H.after i hi j hn hj
    exact he j hn (h ▸ hj)
  have hreach (k : ℕ) : ∃ j ∈ U, O.cyclic.pos a + k = O.cyclic.pos j := by
    induction k with
    | zero => exact ⟨a,H.left,by simp⟩
    | succ k ih =>
      obtain ⟨j,hj,hs⟩ := ih
      obtain ⟨i,hi⟩ := O.cyclic.pos.surjective (O.cyclic.pos j + 1)
      exact ⟨i,hstep j hj i hi.symm,by rw [Nat.cast_succ,← add_assoc,hs,hi]⟩
  obtain ⟨j,hj,he'⟩ := hreach (O.cyclic.pos z - O.cyclic.pos a).val
  rw [ZMod.natCast_zmod_val,add_sub_cancel] at he'
  exact hz ((O.cyclic.pos.injective he').symm ▸ hj)

theorem Segment.through (H : O.Segment U d a b) (K : O.Segment T f c e)
    (hd : Disjoint U T) (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ)
    (hr : d+2 < r) (ha : O.cyclic.pos z + 1 = O.cyclic.pos a) :
    O.cyclic.pos b + 1 = O.cyclic.pos c ∧ O.cyclic.pos e + 1 = O.cyclic.pos z := by
  simp only [Finset.mem_union,not_or] at hz
  have hs (i : Fin m) : i = z ∨ i ∈ U ∨ i ∈ T := by
    simpa only [Finset.mem_insert,Finset.mem_union] using
      (show i ∈ insert z (U ∪ T) by rw [hall]; simp)
  constructor
  · obtain ⟨i,hi,he⟩ := H.exit hz.1
    rcases hs i with rfl|h|h
    · exact (H.unique_side hr _ ha he).elim
    · contradiction
    · rwa [← K.before i h b (Finset.disjoint_left.mp hd H.right) he]
  · obtain ⟨i,hi,he⟩ := K.exit hz.2
    rcases hs i with rfl|h|h
    · exact he
    · rw [H.before i h e (Finset.disjoint_right.mp hd K.right) he] at he
      have hh := O.cyclic.pos.injective (add_right_cancel (ha.trans he.symm))
      exact (hz.2 (hh.symm ▸ K.right)).elim
    · contradiction

theorem Segment.traversal (H : O.Segment U d a b) (K : O.Segment T f c e)
    (hd : Disjoint U T) (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ)
    (hr : d+2 < r) (hs : f+2 < r) :
    (O.cyclic.pos z + 1 = O.cyclic.pos a ∧ O.cyclic.pos b + 1 = O.cyclic.pos c ∧
      O.cyclic.pos e + 1 = O.cyclic.pos z) ∨
    (O.cyclic.pos z + 1 = O.cyclic.pos c ∧ O.cyclic.pos e + 1 = O.cyclic.pos a ∧
      O.cyclic.pos b + 1 = O.cyclic.pos z) := by
  obtain ⟨i,hi⟩ := O.cyclic.pos.surjective (O.cyclic.pos z + 1)
  have h : i ∈ insert z (U ∪ T) := by rw [hall]; simp
  simp only [Finset.mem_insert,Finset.mem_union] at h
  rcases h with rfl|h|h
  · have h1 : (1 : ZMod r) = 0 := add_left_cancel (hi.symm.trans (add_zero _).symm)
    exact (Segment.nonzero (q := 1) (by decide) (by omega : 1 < r) (by simpa using h1)).elim
  · have ha := H.before i h z (fun hh => hz (Finset.mem_union_left _ hh)) hi.symm
    rw [ha] at hi
    exact .inl ⟨hi.symm,H.through K hd hz hall hr hi.symm⟩
  · have hc := K.before i h z (fun hh => hz (Finset.mem_union_right _ hh)) hi.symm
    rw [hc] at hi
    exact .inr ⟨hi.symm,K.through H hd.symm (by rwa [Finset.union_comm])
      (by rwa [Finset.union_comm]) hs hi.symm⟩

end Polygon.Transfer.Shear.Order

