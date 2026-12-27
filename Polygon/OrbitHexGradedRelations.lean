import Polygon.OrbitHexGradedReps
import Polygon.OrbitHexGradedMon

/-! Soundness of the signed reductions for the actual projected rows.
A three-step negative cycle kills its row over the reals. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitFactor OrbitMark Module

variable {ι : Type} [Fintype ι] (A : Invariants 6 ι)

def col (i : Fin 6) (j : Fin (width i)) := row A (rep i j)

lemma step_sound {m a b : W} (h : step m a b = true) :
    row A m = -row A (twist a ++ b) := by
  simp only [step,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    List.isPerm_iff] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,ha'⟩,hb'⟩,hp⟩ := h
  have nz {x : W} (h : x.isEmpty = false) : x ≠ [] := by
    rintro rfl
    contradiction
  exact (row_perm A hp).trans (flip_eq A (nz ha) (nz hb) ha' hb')

lemma cancel {x : Row ι} (h : x = -x) : x = 0 := by
  ext y
  exact neg_eq_self.mp (congrArg (fun q : Row ι => q y) h.symm)

lemma checked_sound {i : Fin 6} {m : W} {c : Cert} (h : check (reps i) m c = true) :
    row A m = 0 ∨ ∃ j, row A m = col A i j ∨ row A m = -col A i j := by
  cases c with
  | keep =>
    obtain ⟨j,hj⟩ := rep_mem (i:=i) (show m ∈ reps i by simpa [check] using h)
    exact Or.inr ⟨j,Or.inl (congrArg (row A) hj.symm)⟩
  | mirror t =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.isPerm_iff] at h
    obtain ⟨j,hj⟩ := rep_mem h.1
    exact Or.inr ⟨j,Or.inl ((row_twist A m).symm.trans ((row_perm A h.2).trans
      (congrArg (row A) hj.symm)))⟩
  | flip a b t =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.isPerm_iff] at h
    obtain ⟨j,hj⟩ := rep_mem h.1.1
    refine Or.inr ⟨j,Or.inr ?_⟩
    rw [step_sound A h.1.2,row_perm A h.2,col,hj]
  | cancel a b =>
    simp only [check,Bool.and_eq_true,List.isPerm_iff] at h
    left
    apply cancel
    exact (step_sound A h.1).trans (congrArg Neg.neg (row_perm A h.2))
  | triangle a b c d e f =>
    simp only [check,Bool.and_eq_true,List.isPerm_iff] at h
    left
    apply cancel
    calc
      row A m = -row A (twist a ++ b) := step_sound A h.1.1.1
      _ = -row A m := by
        rw [step_sound A h.1.1.2,step_sound A h.1.2,row_perm A h.2,neg_neg]

theorem classified (i : Fin 6) (m : W) (hl : m.length = i.val+1) :
    row A m = 0 ∨ ∃ j, row A m = col A i j ∨ row A m = -col A i j := by
  by_cases h : weight m = 0
  · obtain ⟨j,l,hl',hp⟩ := block_complete hl h
    obtain ⟨c,hc⟩ := certified i j _ hl'
    rw [← row_perm A hp]
    exact checked_sound A hc
  · exact Or.inl (row_nonzero_weight A h)

theorem row_mem (i : Fin 6) (m : W) (hl : m.length = i.val+1) :
    row A m ∈ Submodule.span ℝ (Set.range (col A i)) := by
  rcases classified A i m hl with h | ⟨j,h|h⟩
  · rw [h]; exact Submodule.zero_mem _
  · rw [h]; exact Submodule.subset_span (Set.mem_range_self j)
  · rw [h]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self j))

end Polygon.Hexagon.Graded

