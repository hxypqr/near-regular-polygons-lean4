import Polygon.CornerRateCircle
import Polygon.CornerRateCycle

/-! Start with a finite cover by open semicircles. A countable dense
sequence of additional directions then yields the required nested fans. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

lemma arcTurn_lt_pi {a b : ℝ} (ha : a ∈ Ico 0 (2*π)) (hb : b ∈ Ico 0 (2*π))
    (h : 0 < sin (b-a)) : arcTurn a b < π := by
  have hs : 0 < sin (arcTurn a b) := by
    unfold arcTurn
    split
    · exact h
    rw [show b+2*π-a = b-a+2*π by ring,sin_add_two_pi]
    exact h
  have hu : arcTurn a b ≤ 2*π := by
    unfold arcTurn
    split <;> linarith [ha.1,hb.2]
  by_contra! h'
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h') (by linarith)
  rw [sin_sub_pi] at hh
  linarith

structure Samples (C : ClosedCut) where
  seq : ℕ → Finset C.S
  zero : ∀ k, (⟨0,C.zero⟩ : C.S) ∈ seq k
  nested : Monotone seq
  dense : Dense (⋃ k, (seq k : Set C.S))
  cover : ∀ k, ∀ x ∈ Ico (0:ℝ) (2*π), ∃ b ∈ seq k, arcTurn x b.val < π

namespace CircleSupport
variable {P : PlanarLaw} {K : Body} (A : CircleSupport P K)

theorem exists_samples : Nonempty (Samples A.C) := by
  classical
  let U (b : A.C.S) := {x : ℝ | 0 < sin (b.val - x)}
  have ho (b) : IsOpen (U b) := isOpen_lt continuous_const (by fun_prop)
  have hc : Icc 0 (2*π) ⊆ ⋃ b, U b := by
    intro x _
    obtain ⟨t,ht,h⟩ := A.sees x
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,h⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  let z : A.C.S := ⟨0,A.C.zero⟩
  haveI : Nonempty A.C.S := ⟨z⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq A.C.S
  let s := fun k => insert z (T ∪ (Finset.range k).image u)
  refine ⟨⟨s,fun _ => Finset.mem_insert_self _ _,?_,?_,?_⟩⟩
  · intro k l hkl
    exact Finset.insert_subset_insert z (Finset.union_subset_union (Finset.Subset.refl T)
      (Finset.image_subset_image (Finset.range_mono hkl)))
  · apply (show Dense (range u) from hu).mono
    rintro _ ⟨k,rfl⟩
    exact mem_iUnion.mpr ⟨k+1,Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_self _))))⟩
  intro k x hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hT (Ico_subset_Icc_self hx))
  obtain ⟨h,h'⟩ := mem_iUnion.mp hb
  exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_union_left _ h),
    arcTurn_lt_pi hx (A.C.sub b.property) h'⟩

end CircleSupport
end Polygon.CornerRate
