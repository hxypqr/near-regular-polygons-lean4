import Polygon.OrbitShearAlignFrame

/-! # Single-edge checks suffice for the covector of a whole string -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m r d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {O : Order n r (Fin m)} {T : Finset (Fin m)} {x : Fin m}
    {F : Fin m → Label n A} {g : DihedralGroup n} {s : Bool} {o : Fin m → ℕ}
    {u : ZMod n} {p : Fin m → ℝ}

/-- Edgewise comparison, with no cyclic order or product of residues.
Only two choices of copy on a given edge can occur. -/
def EdgeRows (F : Fin m → Label n A) (p : Fin m → ℝ) (T : Finset (Fin m))
    (o : Fin m → ℕ) (d : ℕ) (u : ZMod n) (f : ℕ → space n → ℝ) : Prop :=
  ∀ j ≤ d, ∀ i ∈ T, o i = min j (d-j) → ∀ b : Bool, ∀ y : space n,
    (F i).form (p i) (action n (edgeCopy (F i).j (u+j) b)⁻¹ y) = f j y

def reindexSide (d : ℕ) (s : Bool) (j : ℕ) := if s then d-j else j

lemma sum_reindexSide (d : ℕ) (s : Bool) (f : ℕ → ℝ) :
    ∑ j ∈ range (d+1), f (reindexSide d s j) = ∑ j ∈ range (d+1), f j := by
  cases s with
  | false => rfl
  | true =>
    apply Finset.sum_bij (fun j _ => d-j)
    · intro j hj
      simp only [mem_range] at *
      omega
    · intro a ha b hb h
      simp only [mem_range] at *
      omega
    · intro b hb
      simp only [mem_range] at *
      exact ⟨d-b,by omega,by omega⟩
    · intro j hj
      rfl

omit [NeZero r] in
lemma form_factor (i : Fin m) (h : DihedralGroup n) (he : g⁻¹ * O.symm i = h)
    (F : Fin m → Label n A) (p : Fin m → ℝ) (y : space n) :
    (F i).form (p i) (action n (O.symm i)⁻¹ y) =
      (F i).form (p i) (action n h⁻¹ (action n g⁻¹ y)) := by
  rw [show O.symm i = g*h by rw [← he,mul_inv_cancel_left],mul_inv_rev,map_mul]
  rfl

namespace Run
variable (H : O.Run F g s T o d u x)
include H

theorem row_slot (hl : O.legal F) (hd : n ∣ d) {j : ℕ} (hj : j ≤ d) :
    let i := O.slot x j
    let k := reindexSide d s j
    k ≤ d ∧ i ∈ T ∧ o i = min k (d-k) ∧
      g⁻¹ * O.symm i = edgeCopy (F i).j (u+k) (xor s (O.rev i)) := by
  have h : (reindexSide d s j : ZMod n) = j * jump n s false := by
    cases s
    · simp [reindexSide,jump]
    · simp [reindexSide,jump,Nat.cast_sub hj,(ZMod.natCast_eq_zero_iff d n).mpr hd]
  dsimp only
  refine ⟨?_,H.mem hj,?_,?_⟩
  · unfold reindexSide
    split <;> omega
  · rw [H.depth j hj]
    unfold reindexSide
    split <;> omega
  · rw [h]
    exact H.copy_slot hl hj

theorem sum_rows (hl : O.legal F) (hd : n ∣ d) {f : ℕ → space n → ℝ}
    (hf : EdgeRows F p T o d u f) (y : space n) :
    ∑ i ∈ T, (F i).form (p i) (action n (O.symm i)⁻¹ y) =
      ∑ j ∈ range (d+1), f j (action n g⁻¹ y) := by
  rw [H.segment.choose_spec.sum_slots H.short H.size,
    ← sum_reindexSide d s (fun j => f j (action n g⁻¹ y))]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hk,hi,ho,he⟩ := H.row_slot hl hd (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [form_factor _ _ he]
  exact hf _ hk _ hi ho _ _

end Run
end Polygon.Transfer.Shear.Order

