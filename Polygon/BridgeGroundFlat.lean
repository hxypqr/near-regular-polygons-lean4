import Polygon.BridgeGroundSector
import Polygon.CapacityCornerInverse

/-! # A half-disk chart at a point of an open side -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Set Real Filter Topology Contact Tangential Metric

variable {n : ℕ} [NeZero n] {K : Body} {s ρ : ℝ}

def foot (i : Fin n) (s : ℝ) := vertex n i + s • (vertex n (i+1)-vertex n i)

lemma foot_eq (hn : 3 ≤ n) (hK : Regular n K) (i : Fin n) (hs : s ∈ Icc (0:ℝ) 1) :
    (Side.point hn hK i s).val = foot i s := side_affine hn hK _ hs

lemma foot_touch (hn : 3 ≤ n) (i : Fin n) (s : ℝ) :
    dot (normal n i) (foot i s) = apothem n := by
  rw [foot,map_add,map_smul,map_sub,(reference_frame hn).start,edge_end hn,sub_self,smul_zero,add_zero]

lemma foot_strict (hn : 3 ≤ n) (i : Fin n) (hs : s ∈ Ioo (0:ℝ) 1)
    (j : Fin n) (hj : j ≠ i) : dot (normal n j) (foot i s) < apothem n := by
  have H := reference_frame hn
  have hx := H.vertex_mem i j
  have hy := H.vertex_mem (i+1) j
  rw [foot,map_add,map_smul,map_sub,smul_eq_mul]
  by_cases he : i = j+1
  · have hh : i+1 ≠ j := fun e => (Frame.adjacent_ne hn i).2.2 ((sub_eq_iff_eq_add.mpr he).trans e.symm)
    have ht := edge_strict hn j (i+1) hh (by simpa using hj.symm)
    nlinarith [mul_lt_mul_of_pos_left ht hs.1,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2.le)]
  have ht := edge_strict hn j i hj.symm he
  nlinarith [mul_lt_mul_of_pos_left ht (sub_pos.mpr hs.2),mul_le_mul_of_nonneg_left hy hs.1.le]

lemma foot_smooth_point (hn : 3 ≤ n) (hK : Regular n K) (i : Fin n) (hs : s ∈ Ioo (0:ℝ) 1) :
    foot i s ∈ K.pts ∧ foot i s ∉ K.pts.extremePoints ℝ := by
  have hv (l : Fin n) : vertex n l ∈ K.pts := by
    rw [Chord.reg hn hK]
    exact (reference_frame hn).vertex_mem l
  have he : foot i s ∈ openSegment ℝ (vertex n i) (vertex n (i+1)) := by
    refine ⟨1-s,s,sub_pos.mpr hs.2,hs.1,sub_add_cancel _ _,?_⟩
    unfold foot
    module
  refine ⟨K.convex.openSegment_subset (hv _) (hv _) he,fun h => ?_⟩
  have hz : vertex n i = foot i s := h.2 (hv _) (hv _) he
  have hnz := foot_strict hn i hs (i-1) (Frame.adjacent_ne hn i).1
  rw [← hz,(reference_frame hn).prev] at hnz
  exact lt_irrefl _ hnz

structure HalfDisk (i : Fin n) (s ρ : ℝ) : Prop where
  interior : s ∈ Ioo (0:ℝ) 1
  radius : 0 < ρ
  slack : ∀ x ∈ closedBall (foot i s) ρ, ∀ j : Fin n, j ≠ i → dot (normal n j) x < apothem n

lemma half_disk (hn : 3 ≤ n) (i : Fin n) (hs : s ∈ Ioo (0:ℝ) 1) (Λ : ℝ) :
    ∃ ρ : ℝ, HalfDisk i s ρ ∧ Λ * ρ^2 ≤ 1 := by
  have he : ∀ᶠ x in 𝓝 (foot i s), ∀ j : Fin n, j ≠ i → dot (normal n j) x < apothem n := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j ≠ i
    · exact ((Chord.below_open j).eventually_mem (foot_strict hn i hs j hj)).mono fun _ h _ => h
    simp [not_ne_iff.mp hj]
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  have ht : Tendsto (fun u : ℝ => Λ*u^2) (𝓝[>] 0) (𝓝 0) := by
    have hI : Tendsto (fun u => u) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hI.pow 2).const_mul Λ
  have H : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨u,hu,hl⟩ := (H.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨u,⟨hs,hu.1,fun _ hx => hb (closedBall_subset_closedBall hu.2.le hx)⟩,hl.le⟩

end SideKernel
end Polygon
