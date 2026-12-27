import Polygon.OrbitSectorSplitDef

/-! # Induction over finite interior grids by peeling off the first observation -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction

lemma grid_decomposition (J : Finset Time) (hj : ∀ t ∈ J, t ∈ Ioo start finish)
    (hne : J.Nonempty) :
    ∃ (c : Scalar.Cut) (I : Finset Time), (∀ t ∈ I, t ∈ Ioo start finish) ∧
      I.card < J.card ∧ J = insert c.point (I.image c.after) := by
  let m := J.min' hne
  have hm : m ∈ J := J.min'_mem hne
  have ha : 0 < m.val := (hj m hm).1
  have hb : m.val < 1 := (hj m hm).2
  let c : Scalar.Cut := ⟨m.val,1-m.val,ha,sub_pos.mpr hb,by ring⟩
  have hex (t : Time) (ht : t ∈ J.erase m) :
      ∃ s ∈ Ioo start finish, c.after s = t := by
    obtain ⟨hne',ht'⟩ := Finset.mem_erase.mp ht
    have hlt : m < t := lt_of_le_of_ne (J.min'_le _ ht') (Ne.symm hne')
    rcases c.cover t with ⟨s,hs⟩|⟨s,hs⟩
    · exact False.elim (hlt.not_ge (hs ▸ c.le_point s))
    have he : c.a + c.b*s.val = t.val := congrArg Subtype.val hs
    have ht₀ : c.a < t.val := hlt
    have ht₁ : t.val < 1 := (hj t ht').2
    refine ⟨s,⟨?_,?_⟩,hs⟩
    · change 0 < s.val
      exact pos_of_mul_pos_right (by linarith : 0 < c.b*s.val) c.hb.le
    change s.val < 1
    apply lt_of_mul_lt_mul_left _ c.hb.le
    linarith [c.total]
  choose! f hf he using hex
  let I := (J.erase m).image f
  refine ⟨c,I,?_,lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hm),?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact hf _ hs
  have hI : I.image c.after = J.erase m := by
    unfold I
    rw [Finset.image_image]
    exact (Finset.image_congr (show Set.EqOn (c.after ∘ f) id ↑(J.erase m) from
      fun t ht => he t ht)).trans Finset.image_id
  rw [hI,show c.point = m from rfl,Finset.insert_erase hm]

theorem grid_induction {P : Finset Time → Prop} (base : P ∅)
    (step : ∀ (c : Scalar.Cut) (I : Finset Time), (∀ t ∈ I, t ∈ Ioo start finish) →
      P I → P (insert c.point (I.image c.after)))
    (J : Finset Time) (hj : ∀ t ∈ J, t ∈ Ioo start finish) : P J := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | h n ih =>
    by_cases h : J.Nonempty
    · obtain ⟨c,I,hi,hlt,he⟩ := grid_decomposition J hj h
      rw [he]
      exact step c I hi (ih I.card (hlt.trans_eq hn) I hi rfl)
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact base

end Hinge.Tent.FourBridge
end Polygon
