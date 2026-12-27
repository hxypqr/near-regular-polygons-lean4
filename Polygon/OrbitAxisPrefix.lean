import Polygon.OrbitGramCoefficient
import Polygon.OrbitRouteBetween

/-! # Distances from the preceding tip on the stationary axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

structure Prefix (G : CornerPlan e T X) (u : Samples k) where
  a : Samples k
  pos : ∀ i, 0 < a i
  reset : ∀ i ∈ G.cuts, a i = afterGap e X u i
  step : ∀ i ∉ G.cuts, a i = a (previous i) + straightGap T u i

theorem Spaced.prefix (h : G.Spaced u) (hc : G.cuts.Nonempty) :
    Nonempty (G.Prefix u) := by
  obtain ⟨c,hc⟩ := hc
  let scan : ℕ → ℝ := Nat.rec (afterGap e X u c)
    (fun j d => if c + (j:Fin (k+1)) + 1 ∈ G.cuts then
      afterGap e X u (c + j + 1) else d + straightGap T u (c + j + 1))
  have eq (j : ℕ) : scan (j+1) = if c + (j:Fin (k+1)) + 1 ∈ G.cuts then
      afterGap e X u (c + j + 1) else scan j + straightGap T u (c + j + 1) := rfl
  have hp (j : ℕ) : 0 < scan j := by
    induction j with
    | zero => exact ((h c).1 hc).2
    | succ j ih =>
      rw [eq]
      split
      · exact ((h _).1 (by assumption)).2
      · exact add_pos ih ((h _).2 (by assumption))
  let a := fun i : Fin (k+1) => scan (i-c).val
  have he (i : Fin (k+1)) : a i =
      if i ∈ G.cuts then afterGap e X u i else a (previous i) + straightGap T u i := by
    by_cases hi : i = c
    · subst i
      rw [if_pos hc]
      unfold a
      rw [sub_self,Fin.val_zero]
      rfl
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show (i-c).val ≠ 0 from fun h' =>
      hi (sub_eq_zero.mp (Fin.ext h')))
    have hu : c + (j:Fin (k+1)) + 1 = i := by
      have hh : ((j+1:ℕ):Fin (k+1)) = i-c := by
        rw [show j+1 = (i-c).val from hj.symm,Fin.cast_val_eq_self]
      rw [Nat.cast_succ] at hh
      rw [add_assoc,hh,add_sub_cancel]
    have hv : (previous i-c).val = j := by
      have hj' : j < k+1 := by have hh := (i-c).isLt; omega
      rw [previous_sub,←hu,add_sub_cancel_right,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt hj']
    simp only [a,hj,eq,hu,hv]
  refine ⟨⟨a,fun i => hp _,fun i hi => (he i).trans (if_pos hi),
    fun i hi => (he i).trans (if_neg hi)⟩⟩

namespace Prefix
variable {r : ℕ} [NeZero r] (A : G.Prefix u) (hc : G.cuts.card = r)

theorem through (i : Fin r) (d : ℕ) (hd : d ≤ between hc i) :
    A.a (atSlot hc i + (d:Fin (k+1))) = radial e X (atSlot hc i) +
      (∑ j ∈ Finset.range d, T (atSlot hc i + (j:Fin (k+1)) + 1)) +
        u (atSlot hc i + (d:Fin (k+1))) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,Finset.range_zero,Finset.sum_empty,A.reset _ (marked hc i),
      afterGap,radial]
  | succ d ih =>
    rw [Nat.cast_succ,←add_assoc,A.step _ (no_intermediate hc i d hd),straightGap,
      previous_sub,add_sub_cancel_right,ih (Nat.le_of_succ_le hd),Finset.sum_range_succ]
    ring

theorem leg (i : Fin r) :
    A.a (previous (atSlot hc (i+1))) + beforeGap e X u (atSlot hc (i+1)) = length hc i := by
  have ht := A.through hc i (between hc i) le_rfl
  rw [eq_sub_of_add_eq (arrival hc i),← previous_sub] at ht
  have h := G.corner _ (marked hc (i+1))
  rw [cornerTime] at h
  rw [ht,beforeGap,length,charge,Finset.sum_range_succ,arrival]
  unfold radial tip
  linarith

theorem prod_legs : (∏ i ∈ G.cuts, (A.a (previous i) + beforeGap e X u i)) =
    ∏ i, length hc i := by
  let f := fun i => A.a (previous i) + beforeGap e X u i
  calc
    _ = ∏ i, f (atSlot hc i) := by
      symm
      exact Finset.prod_bij (fun i _ => atSlot hc i) (fun i _ => marked hc i)
        (fun _ _ _ _ h => (at_strict hc).injective h)
        (fun j hj => by obtain ⟨i,hi⟩ := enumerate hc hj; exact ⟨i,Finset.mem_univ _,hi⟩)
        (fun _ _ => rfl)
    _ = ∏ i, f (atSlot hc (i+1)) := (Equiv.prod_comp (Equiv.addRight 1)
      (fun i => f (atSlot hc i))).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => A.leg hc i)

end Prefix

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
