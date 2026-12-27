import Polygon.OrbitShearAlignChord
import Polygon.OrbitShearAlignFrame
import Polygon.OrbitBandOrientation

/-! # A canonical legal order for the complete list of arms -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n N m : ℕ} [NeZero n] [NeZero m] {A : Piece n → Prop}

def standardOrder (F : Fin m → Label n A) : Order n m (Fin m) where
  lab := Equiv.refl _
  symm i := if (F i).chord then closingCopy (F i).j else edgeCopy (F i).j i.val false
  rev _ := false

lemma standard_sign {F : Fin m → Label n A} {i : Fin m} (h : (F i).chord = false) :
    (standardOrder F).cyclic.sign i = false := by
  simp [standardOrder,cyclic,h,mirrorFlag,edgeCopy,Shear.sign]

omit [NeZero m] in
lemma standard_begin {F : Fin m → Label n A} {i : Fin m} (h : (F i).chord = false) :
    (standardOrder F).beginV F 1 i = i.val := by
  simp [beginV,standardOrder,h,edgeCopy,perm,posIdx]

lemma standard_end {F : Fin m → Label n A} {i : Fin m} (h : (F i).chord = false) :
    (standardOrder F).endV F 1 i = i.val + 1 := by
  rw [endV_eq,standard_begin h,standard_sign h,h]
  rfl

omit [NeZero m] in
lemma standard_chord {F : Fin m → Label n A} {i : Fin m} (h : (F i).chord = true) :
    (standardOrder F).beginV F 1 i = 2 ∧ (standardOrder F).endV F 1 i = 0 := by
  simpa only [beginV,endV,standardOrder,h,if_true,Bool.false_eq_true,if_false,
    inv_one,one_mul] using closingCopy_ends (F i).j

omit [NeZero n] [NeZero m] in
lemma last_step (N : ℕ) :
    (Fin.last (4*N+2) : Fin (4*N+3)) + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 4*N+3),
    Fin.val_last,Fin.val_zero]
  exact Nat.mod_self _

variable {F : Fin (4*N+3) → Label n A}

theorem standard_legal (hN : n ∣ N) (hc : (F (Fin.last (4*N+2))).chord = true)
    (hs : ∀ i, i ≠ Fin.last (4*N+2) → (F i).chord = false) :
    (standardOrder F).legal F := by
  have e (i : Fin (4*N+3)) :
      (standardOrder F).endV F 1 i = (standardOrder F).beginV F 1 (i+1) := by
    by_cases h : i = Fin.last (4*N+2)
    · subst i
      have he : (0 : Fin (4*N+3)) ≠ Fin.last (4*N+2) := by
        simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_last]; omega
      rw [(standard_chord hc).2,last_step,standard_begin (hs _ he),Fin.val_zero,Nat.cast_zero]
    have h' : i.val + 1 < 4*N+3 := by
      rw [Fin.ext_iff,Fin.val_last] at h
      omega
    have hj : (i+1).val = i.val+1 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 4*N+3),Nat.mod_eq_of_lt h']
    rw [standard_end (hs i h)]
    by_cases hy : i+1 = Fin.last (4*N+2)
    · rw [hy,(standard_chord hc).1]
      rw [hy,Fin.val_last] at hj
      rw [← Nat.cast_succ,Nat.succ_eq_add_one,← hj,Nat.cast_add,Nat.cast_mul,
        (ZMod.natCast_eq_zero_iff N n).mpr hN]
      simp
    rw [standard_begin (hs _ hy),hj,Nat.cast_succ]
  intro j
  have ej := e (j-1)
  rw [sub_add_cancel] at ej
  simp only [endV,beginV,inv_one,one_mul] at ej
  exact (ZMod.finEquiv n).injective ej

end Polygon.Transfer.Shear.Order

