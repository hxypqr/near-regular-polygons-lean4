import Polygon.OrbitRouteMarkedBlocks

/-! # Endpoints and length of the transition between two selected factors -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CutOrder
open scoped Fin.CommRing
variable {n r : ℕ} [NeZero n] [NeZero r] {s : Finset (Fin n)}
    (h : s.card = r) (X : Fin n → Angular.Op)

theorem between_lt (i : Fin r) : between h i < n := by
  have he : (∑ j : Fin r, (between h j + 1)) = n := by
    have ht := passed_total h
    rw [passed,←Fin.sum_univ_eq_sum_range] at ht
    simp only [Fin.cast_val_eq_self] at ht
    exact ht
  exact (Finset.single_le_sum (f:=fun j => between h j+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq he

theorem between_pos (hs : ∀ j ∈ s, j+1 ∉ s) (i : Fin r) : 0 < between h i := by
  by_contra! he
  have ha := arrival h i
  simp only [Nat.eq_zero_of_le_zero he,Nat.cast_zero,add_zero] at ha
  exact hs _ (marked h i) (ha.symm ▸ marked h (i+1))

theorem follow_bounds (hs : ∀ j ∈ s, j+1 ∉ s) (i : Fin r) :
    0 < (follow h X i).length ∧ (follow h X i).length < n := by
  rw [follow_length]
  exact ⟨between_pos h hs i,between_lt h i⟩

theorem follow_slice (i : Fin r) :
    follow h X i = slice X (atSlot h i+1) (between h i) := by
  apply congrArg List.ofFn
  funext j
  rw [add_right_comm]

theorem follow_first (hs : ∀ j ∈ s, j+1 ∉ s) (i : Fin r) :
    follow h X i = X (atSlot h i+1) :: slice X (atSlot h i+1+1) (between h i - 1) := by
  rw [follow_slice]
  have ht : between h i = 1 + (between h i - 1) := by have := between_pos h hs i;omega
  conv_lhs => rw [ht,slice_add]
  simp [slice,List.ofFn_succ]

theorem follow_last (hs : ∀ j ∈ s, j+1 ∉ s) (i : Fin r) :
    follow h X i = slice X (atSlot h i+1) (between h i - 1) ++
      [X (atSlot h (i+1)-1)] := by
  rw [follow_slice]
  have ht : between h i = (between h i - 1) + 1 := by have := between_pos h hs i;omega
  conv_lhs => rw [ht,slice_add]
  have he : atSlot h i+1 + ((between h i - 1 : ℕ):Fin n) = atSlot h (i+1)-1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [←arrival h i,add_right_comm (atSlot h i) 1,add_assoc (atSlot h i) _ 1,
      ←Nat.cast_one (R:=Fin n),←Nat.cast_add,←ht]
  rw [he]
  simp [slice,List.ofFn_succ]

theorem follow_bound (i : Fin r) {M : ℝ} (hm : 1 ≤ M)
    (hx : ∀ j ∉ s, ‖X j‖ ≤ M) : ‖(follow h X i).prod‖ ≤ M^n := by
  refine (Angular.prod_bound (zero_le_one.trans hm) (u:=follow h X i) ?_).trans
    (pow_le_pow_right₀ hm (by rw [follow_length];exact (between_lt h i).le))
  intro A hA
  obtain ⟨j,hj,rfl⟩ := follow_mem h X i hA
  exact hx j hj

end Polygon.Transfer.NormalForm.Sectors.CutOrder
