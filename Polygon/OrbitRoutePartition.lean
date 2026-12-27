import Polygon.OrbitRouteOrdinal

/-! # Exact duration of the cyclic decomposition into strings of slots -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CutOrder
open Finset
open scoped Fin.CommRing
def top (r : ℕ) [NeZero r] : Fin r := ⟨r-1,by have := NeZero.ne r;omega⟩

variable {m r : ℕ} [NeZero m] [NeZero r]
    {s : Finset (Fin m)} (h : s.card = r) (T : Fin m → ℝ)

/-- Duration after the current marked slot, up to and including the next. -/
def charge (i : Fin r) : ℝ :=
  ∑ j ∈ range (between h i + 1), T (atSlot h i + (Nat.cast j : Fin m) + 1)

def clock (d : ℕ) : ℝ := ∑ j ∈ range d, T ((Nat.cast j : Fin m) + 1)

lemma clock_cycle (d : ℕ) : clock T (m+d) = (∑ i, T i) + clock T d := by
  have he : clock T m = ∑ i, T i := by
    rw [clock,← Fin.sum_univ_eq_sum_range]
    simp only [Fin.cast_val_eq_self]
    exact Equiv.sum_comp (Equiv.addRight (1:Fin m)) T
  rw [clock,Finset.sum_range_add,←he,clock,clock]
  simp

lemma clock_charge (i : Fin r) :
    clock T (stop h i) = clock T (atSlot h i).val + charge h T i := by
  rw [← advance h i,clock,Finset.sum_range_add,clock,charge]
  simp only [Nat.cast_add,Fin.cast_val_eq_self]


lemma split_charge (i : Fin r) :
    charge h T i = clock T (atSlot h (i+1)).val - clock T (atSlot h i).val +
      if i = top r then ∑ j, T j else 0 := by
  have he := clock_charge h T i
  rw [stop] at he
  by_cases hi : i = top r
  · rw [if_pos hi]
    have hh : ¬ i.val+1 < r := by rw [hi];unfold top;dsimp;omega
    rw [if_neg hh,clock_cycle] at he
    linarith
  have hh : i.val+1 < r := by
    have hu : i.val ≠ r-1 := fun h => hi (Fin.ext h)
    omega
  rw [if_pos hh] at he
  rw [if_neg hi]
  linarith

theorem partition : ∑ i, charge h T i = ∑ j, T j := by
  have he : (∑ i, clock T (atSlot h (i+1)).val) = ∑ i, clock T (atSlot h i).val :=
    Equiv.sum_comp (Equiv.addRight (1:Fin r)) (fun i => clock T (atSlot h i).val)
  simp only [split_charge,Finset.sum_add_distrib,Finset.sum_sub_distrib,he,sub_self,
    zero_add,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Polygon.Transfer.NormalForm.Sectors.CutOrder
