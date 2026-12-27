import Polygon.OrbitBandClosure
import Polygon.OrbitBandTraversal

/-! # Removing all internal interactions leaves precisely three factors -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark OrbitMark.Closing
variable {n m r k l d f : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {O : Order n r (Fin m)} {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w : Fin k → ℝ} {U T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}
    {offset : Fin m → ℕ} {a b c e z : Fin m}

def Internal (T : Finset (Fin m)) :=
  Finset.univ.filter (fun e : Fin m × Fin m => e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2)

@[simp] theorem mem_internal {x y : Fin m} :
    (x,y) ∈ Internal T ↔ x ∈ T ∧ y ∈ T ∧ x ≠ y := by simp [Internal]

theorem StringOf.removed (H : StringOf F D l T offset E w) : E = Internal T := by
  induction H with
  | center =>
    ext ⟨x,y⟩
    simp
    grind
  | pair H a c ha hc hac za zc ih =>
    rw [ih]
    ext ⟨x,y⟩
    simp only [mem_internal,bridge,Finset.mem_union,mem_links,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    grind

omit [NeZero n] in
theorem Segment.cross (H : O.Segment U d a b) (hr : 4 ≤ r)
    {x y : Fin m} (hx : x ∈ U) (he : (x,y) ∉ Internal U)
    (hy : O.cyclic.pos x + 1 = O.cyclic.pos y) (hb : O.cyclic.pos b + 1 = O.cyclic.pos c) :
    (x,y) = (b,c) := by
  have hne : x ≠ y := by
    intro h
    rw [h] at hy
    have h1 : (1:ZMod r) = 0 := add_left_cancel (hy.trans (add_zero _).symm)
    exact Segment.nonzero (q := 1) (by decide) (by omega : 1 < r) (by simpa using h1)
  have h := H.after x hx y (fun h => he (mem_internal.mpr ⟨hx,h,hne⟩)) hy
  subst x
  rw [O.cyclic.pos.injective (hy.symm.trans hb)]

omit [NeZero n] in
theorem Segment.product (H : O.Segment U d a b) (K : O.Segment T f c e)
    (hr : 4 ≤ r) (hd : Disjoint U T) (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ)
    (ha : O.cyclic.pos z + 1 = O.cyclic.pos a) (hb : O.cyclic.pos b + 1 = O.cyclic.pos c)
    (he : O.cyclic.pos e + 1 = O.cyclic.pos z) (q : Fin m → Bool) (p : Fin m → ℝ) :
    ∏ i ∈ Finset.univ \ (Internal U ∪ Internal T), O.factor q p i =
      O.factor q p (b,c) * (O.factor q p (e,z) * O.factor q p (z,a)) := by
  simp only [Finset.mem_union,not_or] at hz
  have h₁ := Finset.disjoint_left.mp hd H.right
  have h₂ := Finset.disjoint_right.mp hd K.left
  have hs : ({(b,c),(e,z),(z,a)} : Finset _) ⊆ Finset.univ \ (Internal U ∪ Internal T) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [hz.1,hz.2,h₁,h₂]
  have hf := Finset.prod_subset hs (f := O.factor q p) (by
    rintro ⟨x,y⟩ hi h
    have hn := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_union,not_or] at hn
    have hxy : O.cyclic.pos x + 1 ≠ O.cyclic.pos y := by
      intro hxy
      apply h
      have hx : x ∈ insert z (U ∪ T) := by rw [hall]; simp
      simp only [Finset.mem_insert,Finset.mem_union] at hx
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases hx with rfl|h|h
      · exact .inr (.inr (by rw [O.cyclic.pos.injective (hxy.symm.trans ha)]))
      · exact .inl (H.cross hr h hn.1 hxy hb)
      · exact .inr (.inl (K.cross hr h hn.2 hxy he))
    simp [factor,hxy])
  have hbe : b ≠ e := fun h => h₁ (h.symm ▸ K.right)
  have hbz : b ≠ z := fun h => hz.1 (h ▸ H.right)
  have hez : e ≠ z := fun h => hz.2 (h ▸ K.right)
  rw [← hf]
  simp [hbe,hbz,hez]

end Polygon.Transfer.Shear.Order

