import Polygon.OrbitCylinderWrapTraverse

/-! # Resolving the signed deck shift as an unsigned number of wall crossings -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real
variable {n j m : ℕ} {a b : Bool} {s x y : ℝ}

lemma turns_pair (a : Bool) (m : ℕ) : turns a (m+2) = turns a m := by
  simp [turns]

lemma turns_even (a : Bool) (m : ℕ) : turns a (2*m) = a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,turns_pair,ih]

lemma turns_odd (a : Bool) (m : ℕ) : turns a (2*m+1) = !a := by
  rw [turns,turns_even]

lemma turns_tail (a : Bool) (m : ℕ) : turns a (m+1) = !(turns a m) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact ih (!a)

def sheet (a : Bool) : ℤ := if a then 1 else 0

lemma parity (k : ℤ) (a b : Bool) :
    turns a (sheet b - sheet a + 2*k).natAbs = b := by
  have ha (t : ℤ) : (2*t).natAbs = 2*t.natAbs := by rw [Int.natAbs_mul];rfl
  have hb (t : ℤ) : ∃ r : ℕ, (1+2*t).natAbs = 2*r+1 := by
    by_cases ht : 0 ≤ t
    · exact ⟨t.toNat,by omega⟩
    · exact ⟨(-t-1).toNat,by omega⟩
  cases a <;> cases b
  · simp [sheet,ha,turns_even]
  · obtain ⟨r,hr⟩ := hb k
    simp [sheet,hr,turns_odd]
  · obtain ⟨r,hr⟩ := hb (k-1)
    rw [show sheet false-sheet true+2*k = 1+2*(k-1) by simp [sheet];ring,hr,turns_odd]
    rfl
  · simp [sheet,ha,turns_even]

theorem count {C : Cell n} (hx : 0 < x) (h : C.crosses x y) :
    ∃ (s : ℝ) (m : ℕ), switch s ∧ turns C.left m = C.right ∧
    y/x * width n C.j = C.v-C.u+s*m*pitch n C.j := by
  obtain ⟨k,hk⟩ := h
  let d := sheet C.right - sheet C.left + 2*k
  obtain ⟨s,hs,hd⟩ : ∃ s : ℝ, switch s ∧ s*d.natAbs = d := by
    rcases le_total 0 d with h|h
    · exact ⟨1,.inl rfl,by
        rw [one_mul,← Int.cast_natCast (R := ℝ) d.natAbs]
        exact congrArg (fun j : ℤ => (j:ℝ)) (show (d.natAbs:ℤ) = d by omega)⟩
    · refine ⟨-1,.inr rfl,?_⟩
      rw [neg_one_mul]
      have hh : (d.natAbs:ℤ) = -d := by omega
      exact_mod_cast (show -(d.natAbs:ℤ) = d by omega)
  refine ⟨s,d.natAbs,hs,parity k _ _,?_⟩
  rw [hd,div_mul_eq_mul_div,div_eq_iff hx.ne',hk,Cell.dest,Cell.origin]
  unfold d sheet pitch
  cases C.right <;> cases C.left <;> simp <;> ring

end Polygon.Transfer.Shear.Axis.Strips.Wrap
