import Polygon.OrbitBandPrune

/-! # Iterated residue compression of one complete mirror string

The grammar records only the chosen distinct side labels, beginning
at the center. Contacts and flags of surviving placements are derived
from cyclic order at each stage.
-/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d l : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {w : Fin k → ℝ} {offset : Fin m → ℕ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}

inductive StringOf (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m)) :
    ℕ → Finset (Fin m) → (Fin m → ℕ) → Finset (Fin m × Fin m) → (Fin k → ℝ) → Prop where
  | center (j : Fin m) (hz : (F j).chord = false) :
      StringOf F D 0 {j} (fun _ => 0) ∅ (fun _ => 1)
  | pair {l : ℕ} {T : Finset (Fin m)} {offset : Fin m → ℕ}
      {E : Finset (Fin m × Fin m)} {w : Fin k → ℝ} (H : StringOf F D l T offset E w) (a c : Fin m)
      (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
      (za : (F a).chord = false) (zc : (F c).chord = false) :
      StringOf F D (l+2) (insert a (insert c T)) (deeper T offset)
        (E ∪ bridge a c T) (prune D w a c T)

namespace StringOf
variable (H : StringOf F D l T offset E w)
include H

theorem side (i : Fin m) (hi : i ∈ T) : (F i).chord = false := by
  induction H with
  | center j hz => simpa [Finset.mem_singleton.mp hi] using hz
  | pair H a c ha hc hac za zc ih =>
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact za
    · exact zc
    · exact ih hi

theorem internal (e : Fin m × Fin m) (he : e ∈ E) : e.1 ∈ T ∧ e.2 ∈ T := by
  induction H with
  | center => simp at he
  | pair H a c ha hc hac za zc ih =>
    rcases Finset.mem_union.mp he with h|h
    · simp only [Finset.mem_insert]
      exact ⟨.inr (.inr (ih h).1),.inr (.inr (ih h).2)⟩
    · simp only [bridge,Finset.mem_union,mem_links,Finset.mem_insert,
        Finset.mem_singleton] at h
      rcases h with ((h|h)|h)
      · simp only [Finset.mem_insert]; tauto
      · simp only [Finset.mem_insert]; tauto
      · rcases h with rfl | rfl <;> simp

theorem disjoint (ha : a ∉ T) (hc : c ∉ T) : Disjoint E (bridge a c T) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨h₁,h₂⟩ := H.internal _ he
  have h₃ : e.1 ≠ a := fun h => ha (h ▸ h₁)
  have h₄ : e.2 ≠ a := fun h => ha (h ▸ h₂)
  have h₅ : e.1 ≠ c := fun h => hc (h ▸ h₁)
  have h₆ : e.2 ≠ c := fun h => hc (h ▸ h₂)
  simp [bridge,h₃,h₄,h₅,h₆] at hf
  rcases hf with rfl|rfl <;> contradiction

theorem aligned (hr : l+1 < r) : Aligned D w T offset l := by
  induction H with
  | center j hz =>
    intro i _
    exact ⟨⟨j,j,Segment.single _ _,rfl,rfl⟩,by simp⟩
  | pair H a c ha hc hac za zc ih =>
    exact (ih (by omega)).extend (by omega) ha hc hac

theorem compress (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+1 < r)
    (hw : ∀ q, RegularAt F D q → BandProof hn hR d (expression D F d q)) :
    Compressed hn hR F D w E d T offset := by
  induction H with
  | center j hz => exact Compressed.start j hw
  | pair H a c ha hc hac za zc ih =>
    obtain ⟨P,hp⟩ := (H.aligned (by omega)).ports (by omega) ha hc hac
    rw [← P.prune_eq]
    exact (ih (by omega)).extend P h₅ hr ha hc hac za zc H.side (H.disjoint ha hc) hp

theorem physical (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : 4 ≤ r) (hl : l+1 < r)
    (hk : 0 < k) (h : ∀ j, (D j).legal F) (M : ∀ i, (F i).Motion)
    (ht : LocalTrace F D hn hR h₅ (by omega) hk h) (d : ℕ) :
    Compressed hn hR F D w E d T offset :=
  H.compress h₅ hr hl (ht.band h₆ M d)

end StringOf
end Polygon.Transfer.Shear.Order

