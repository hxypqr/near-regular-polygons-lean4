import Polygon.Basic

/-! # Successive marked slots in a finite cyclic schedule -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Finset
open scoped Fin.CommRing
variable {m r : ℕ}

namespace CutOrder
variable {s : Finset (Fin m)} (h : s.card = r)

def atSlot (i : Fin r) := s.orderEmbOfFin h i

lemma marked (i : Fin r) : atSlot h i ∈ s := s.orderEmbOfFin_mem h i

lemma at_strict : StrictMono (atSlot h) := (s.orderEmbOfFin h).strictMono

lemma enumerate {j : Fin m} (hj : j ∈ s) : ∃ i, atSlot h i = j := by
  have hu : j ∈ Set.range (s.orderEmbOfFin h) := by
    rw [s.range_orderEmbOfFin h]
    exact hj
  exact hu

variable [NeZero m] [NeZero r]

lemma next_val (i : Fin r) :
    (i+1).val = if i.val+1 < r then i.val+1 else 0 := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  split
  next h => exact Nat.mod_eq_of_lt h
  next h => rw [show i.val+1 = r by omega,Nat.mod_self]

def stop (i : Fin r) : ℕ :=
  if i.val+1 < r then (atSlot h (i+1)).val else m+(atSlot h (i+1)).val

def between (i : Fin r) : ℕ := stop h i - (atSlot h i).val - 1

omit [NeZero m] in
lemma advance (i : Fin r) : (atSlot h i).val + (between h i + 1) = stop h i := by
  have ht : (atSlot h i).val < stop h i := by
    unfold stop
    split
    next hi =>
      apply (show ∀ a b : Fin m, a < b → a.val < b.val from fun _ _ ha => ha)
      apply at_strict h
      change i.val < (i+1).val
      rw [next_val,if_pos hi]
      omega
    next => omega
  unfold between
  omega

lemma arrival (i : Fin r) :
    atSlot h i + (Nat.cast (between h i) : Fin m) + 1 = atSlot h (i+1) := by
  have he := congrArg (Nat.cast : ℕ → Fin m) (advance h i)
  simp only [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self,←add_assoc] at he
  rw [he,stop]
  split <;> simp

lemma no_intermediate (i : Fin r) (d : ℕ) (hd : d < between h i) :
    atSlot h i + (Nat.cast d : Fin m) + 1 ∉ s := by
  intro hj
  obtain ⟨j,he⟩ := enumerate h hj
  let l := (atSlot h i).val + d + 1
  have hl : (atSlot h i).val < l ∧ l < stop h i := by
    have ha := advance h i
    unfold l
    omega
  have hv : (atSlot h j).val = l % m := by
    have hx : atSlot h j = (Nat.cast l : Fin m) := by
      simp only [he,l,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
    rw [hx,Fin.val_natCast]
  by_cases hi : i.val+1 < r
  · rw [stop,if_pos hi] at hl
    rw [Nat.mod_eq_of_lt (hl.2.trans (atSlot h _).isLt)] at hv
    have hn : i < j := (at_strict h).lt_iff_lt.mp (show (atSlot h i).val < (atSlot h j).val by omega)
    have hk : j < i+1 := (at_strict h).lt_iff_lt.mp
      (show (atSlot h j).val < (atSlot h (i+1)).val by omega)
    change j.val < (i+1).val at hk
    rw [next_val,if_pos hi] at hk
    omega
  rw [stop,if_neg hi] at hl
  by_cases hm : l < m
  · rw [Nat.mod_eq_of_lt hm] at hv
    have hn : i < j := (at_strict h).lt_iff_lt.mp (show (atSlot h i).val < (atSlot h j).val by omega)
    omega
  have he' : l-m < (atSlot h (i+1)).val := by omega
  rw [Nat.mod_eq_sub_mod (by omega : m ≤ l),Nat.mod_eq_of_lt (he'.trans (atSlot h _).isLt)] at hv
  have hn : j < i+1 := (at_strict h).lt_iff_lt.mp
    (show (atSlot h j).val < (atSlot h (i+1)).val by omega)
  change j.val < (i+1).val at hn
  rw [next_val,if_neg hi] at hn
  omega

end CutOrder
end Polygon.Transfer.NormalForm.Sectors
