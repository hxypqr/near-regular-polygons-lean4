import Polygon.OrbitSpatialAngularShift

/-! # Remove unmatched angular complements on either side by a finite telescoping sum -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {X Y : Fin (m+4) → Op} {ε : ℝ}

def LocalError (X Y : Fin (m+4) → Op) (ε : ℝ) :=
  ∀ i, (∀ B, B = X (i+1) ∨ B = Y (i+1) → ‖(X i - Y i) * B‖ ≤ ε) ∨
    (∀ A, A = X (i-1) ∨ A = Y (i-1) → ‖A * (X i - Y i)‖ ≤ ε)

def splice (X Y : Fin (m+4) → Op) (s : Finset (Fin (m+4))) (i : Fin (m+4)) :=
  if i ∈ s then Y i else X i

lemma adjacent_ne (i : Fin (m+4)) : i+1 ≠ i := by
  intro h
  have : (1 : Fin (m+4)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have := congrArg Fin.val this
  simp at this

lemma replacement (b : HilbertBasis ι ℂ Ambient) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hx : ControlledWord R M X) (hy : ControlledWord R M Y) (he : LocalError X Y ε)
    (s : Finset (Fin (m+4))) {i : Fin (m+4)} (hi : i ∉ s) :
    ‖total b (splice X Y s) - total b (splice X Y (insert i s))‖ ≤ ε * cost m R M := by
  have hc (t) : ControlledWord R M (splice X Y t) := by
    intro j
    unfold splice
    split
    · exact hy _
    · exact hx _
  have hf (j) (hj : j ≠ i) : splice X Y s j = splice X Y (insert i s) j := by
    simp [splice,hj]
  have hg (j) : splice X Y s j = X j ∨ splice X Y s j = Y j := by
    unfold splice
    split <;> simp
  have ha : splice X Y s i = X i := if_neg hi
  have hb : splice X Y (insert i s) i = Y i := if_pos (Finset.mem_insert_self _ _)
  rcases he i with h | h
  · refine (pair b hr hm (hc _) (hc _) i (fun j hj _ => hf j hj)).trans
      (mul_le_mul_of_nonneg_right ?_ (cost_nonneg _ _ hm))
    rw [ha,hb,← hf _ (adjacent_ne i),← sub_mul]
    exact h _ (hg _)
  · have hn : i-1 ≠ i := fun hh => adjacent_ne i (by rw [← hh,sub_add_cancel,hh])
    refine (pair b hr hm (hc _) (hc _) (i-1) (fun j _ hj =>
      hf j (by simpa using hj))).trans (mul_le_mul_of_nonneg_right ?_ (cost_nonneg _ _ hm))
    rw [sub_add_cancel,ha,hb,← hf _ hn,← mul_sub]
    exact h _ (hg _)

end Polygon.Transfer.NormalForm.Sectors.Angular

