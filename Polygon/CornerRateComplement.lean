import Polygon.CornerRateAngular

/-! Intrinsic gap labels of a closed subset of a cut circle. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles

structure ClosedCut where
  S : Set ℝ
  zero : 0 ∈ S
  sub : S ⊆ Ico 0 (2*π)
  closed : IsClosed (insert (2*π) S)

namespace ClosedCut
variable (C : ClosedCut)

def Gap := {p : ℝ × ℝ // p.1 ∈ C.S ∧ p.2 ∈ insert (2*π) C.S ∧
    p.1 < p.2 ∧ ∀ y ∈ C.S, y ∉ Ioo p.1 p.2}

def a (i : C.Gap) := i.val.1
def b (i : C.Gap) := i.val.2
def δ (i : C.Gap) := C.b i - C.a i

lemma positive (i : C.Gap) : 0 < C.δ i := sub_pos.mpr i.property.2.2.1
lemma left (i : C.Gap) : 0 ≤ C.a i := (C.sub i.property.1).1
lemma finish (i : C.Gap) : C.a i + C.δ i = C.b i := add_sub_cancel _ _

lemma end_le {x} (hx : x ∈ insert (2*π) C.S) : x ≤ 2*π := by
  rcases hx with rfl|h
  · exact le_rfl
  exact (C.sub h).2.le

lemma right (i : C.Gap) : C.a i + C.δ i ≤ 2*π := by
  rw [C.finish]
  exact C.end_le i.property.2.1

lemma avoid (i : C.Gap) {y} (hy : y ∈ insert (2*π) C.S) : y ∉ Ioo (C.a i) (C.b i) := by
  rcases hy with rfl|h
  · exact fun h => (C.end_le i.property.2.1).not_gt h.2
  exact i.property.2.2.2 _ h

lemma disjoint (i j : C.Gap) (hne : i ≠ j) :
    Disjoint (Ioo (C.a i) (C.a i + C.δ i)) (Ioo (C.a j) (C.a j + C.δ j)) := by
  rw [C.finish,C.finish]
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h₁ : C.a i = C.a j := by
    rcases lt_trichotomy (C.a i) (C.a j) with h|h|h
    · exact (C.avoid i (mem_insert_of_mem _ j.property.1) ⟨h,hj.1.trans hi.2⟩).elim
    · exact h
    · exact (C.avoid j (mem_insert_of_mem _ i.property.1) ⟨h,hi.1.trans hj.2⟩).elim
  have h₂ : C.b i = C.b j := by
    rcases lt_trichotomy (C.b i) (C.b j) with h|h|h
    · exact (C.avoid j i.property.2.1 ⟨hj.1.trans hi.2,h⟩).elim
    · exact h
    · exact (C.avoid i j.property.2.1 ⟨hi.1.trans hj.2,h⟩).elim
  exact hne (Subtype.ext (Prod.ext h₁ h₂))

lemma arcs : C.S = Ico 0 (2*π) \ (⋃ i, Ioo (C.a i) (C.a i + C.δ i)) := by
  ext x
  constructor
  · refine fun hx => ⟨C.sub hx,fun h => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [C.finish] at hi
    exact i.property.2.2.2 _ hx hi
  rintro ⟨hx,hm⟩
  by_contra h
  let A := insert (2*π) C.S ∩ Iic x
  let B := insert (2*π) C.S ∩ Ici x
  have hA : BddAbove A := ⟨x,fun _ ha => ha.2⟩
  have hB : BddBelow B := ⟨x,fun _ hb => hb.2⟩
  have ha : sSup A ∈ A := (C.closed.inter isClosed_Iic).csSup_mem
    ⟨0,mem_insert_of_mem _ C.zero,hx.1⟩ hA
  have hb : sInf B ∈ B := (C.closed.inter isClosed_Ici).csInf_mem
    ⟨2*π,mem_insert _ _,hx.2.le⟩ hB
  have ha' : sSup A ∈ C.S := (mem_insert_iff.mp ha.1).resolve_left
    (ne_of_lt (lt_of_le_of_lt ha.2 hx.2))
  have hl : sSup A < x := lt_of_le_of_ne ha.2 (fun he => h (he ▸ ha'))
  have hr : x < sInf B := lt_of_le_of_ne hb.2 (by
    intro he
    exact (show x ∉ insert (2*π) C.S from fun hin =>
      h ((mem_insert_iff.mp hin).resolve_left hx.2.ne)) (he.symm ▸ hb.1))
  have he : ∀ y ∈ C.S, y ∉ Ioo (sSup A) (sInf B) := by
    intro y hy hxy
    rcases le_total y x with h'|h'
    · exact hxy.1.not_ge (le_csSup hA ⟨mem_insert_of_mem _ hy,h'⟩)
    exact hxy.2.not_ge (csInf_le hB ⟨mem_insert_of_mem _ hy,h'⟩)
  let i : C.Gap := ⟨(sSup A,sInf B),ha',hb.1,hl.trans hr,he⟩
  apply hm
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [C.finish]
  exact ⟨hl,hr⟩

end ClosedCut
end Polygon.CornerRate
