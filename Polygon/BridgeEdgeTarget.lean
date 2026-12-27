import Polygon.BridgeEdgeMask
import Polygon.BridgeEdgeGraph

/-! # The limiting side cutoff agrees with the prescribed boundary function -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential Set Filter Topology Metric Real Clusters
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {R : Body} {a b : ℝ} {χ : ℝ → ℝ}

lemma test_support {B : ContDiffBump (0:ℝ)} {c v p : Plane} (hs : tsupport χ ⊆ Ioo a b)
    (h : test χ B c v p ≠ 0) :
    axialCoord c v p ∈ Ioo a b ∧ |depth c v p| < B.rOut := by
  unfold test at h
  refine ⟨hs (subset_tsupport χ (left_ne_zero_of_mul h)),?_⟩
  by_contra! he
  exact (right_ne_zero_of_mul h) (B.zero_of_le_dist (by simpa [Real.dist_eq] using he))

lemma target (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n)
    (B : ContDiffBump (0:ℝ)) (ha : 0 < a) (hb : b < 1)
    (hs : tsupport χ ⊆ Ioo a b)
    (hi : ∀ x ∈ Icc a b, ∀ y ∈ Ioo (0:ℝ) B.rOut,
      frame (anchor i) (normal n i) (x,y) ∈ interior R.pts)
    (p : Boundary R) :
    test χ B (anchor i) (normal n i) p.val =
      ((layout hn hR).sides i).indicator (χ ∘ (layout hn hR).coord i) p := by
  classical
  let c := anchor i
  let v := normal n i
  have hv : ‖v‖ = 1 := normal_unit _
  have he : ⟪v,c⟫ = apothem n := by
    unfold c anchor v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,normal_unit,one_pow,mul_one]
  have hx : axialCoord c v p.val = readEdge R i p := by
    rw [axialCoord,inner_sub_right]
    have h : ⟪turn v,c⟫ = 0 := by
      unfold c anchor v
      rw [real_inner_smul_right,real_inner_comm,turn_orthogonal,mul_zero]
    rw [h,sub_zero];rfl
  change test χ B c v p.val = _
  by_cases hp : p ∈ (layout hn hR).sides i
  · rw [Set.indicator_of_mem hp,test,hx,depth,he,show ⟪v,p.val⟫ = apothem n from hp.1,sub_self,
      B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le),mul_one]
    rfl
  rw [Set.indicator_of_notMem hp]
  by_contra h
  obtain ⟨h₁,h₂⟩ := test_support hs h
  have hd : 0 ≤ depth c v p.val := by
    rw [depth,he]
    exact sub_nonneg.mpr (bound_face hn hR (R.compact.isClosed.frontier_subset p.property) i)
  rcases hd.eq_or_lt with hd'|hd'
  · have ht : ⟪v,p.val⟫ = apothem n := by
      rw [depth,he] at hd';exact (sub_eq_zero.mp hd'.symm).symm
    refine hp ⟨ht,?_⟩
    have h₃ : axialCoord c v p.val ∈ Ioo (0:ℝ) 1 := ⟨ha.trans h₁.1,h₁.2.trans hb⟩
    have h₄ := point_fold hn hR i _ (Ioo_subset_Icc_self h₃)
    have hh : (point hn hR i (axialCoord c v p.val)).val = p.val := by
      simp only [point,offset_eq (Ioo_subset_Icc_self h₃)]
      rw [hx,readEdge,add_sub_cancel_left]
      exact split_face ht
    rw [hh] at h₄
    rw [h₄]
    exact lt_min h₃.1 (sub_pos.mpr h₃.2)
  have hm := hi _ (Ioo_subset_Icc_self h₁) _ ⟨hd',(le_abs_self _).trans_lt h₂⟩
  change frame c v (coords c v p.val) ∈ interior R.pts at hm
  rw [frame_inverse hv] at hm
  exact p.property.2 hm

end SideKernel.Edge
end Polygon
