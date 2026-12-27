import Polygon.CornerRateAtomic

/-! A group of supporting edges all lying in a small ball has small
total length. Clip the polygon to the ball and compare widths. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X Z : Set Plane} {n : ℕ} {x : Plane} {r : ℝ}

lemma covered_width (hX : Figure X) (hn : 3 ≤ n) (i : Fin n)
    (hc : IsCompact Z) (hz : Z.Nonempty) (hs : Z ⊆ outer n X)
    (ha : ∀ y ∈ outer n X, face (normal i) y = support X (normal i) → y ∈ Z) :
    width (support X) i ≤ width (support Z) i := by
  have hw (j : Fin n) : 0 ≤ width (support X) j :=
    width_nonneg hX.compact hX.nonempty (turn_mem hn) (turn_mem hn) _
  have h (t) (ht : t ∈ Icc (-leftEnd (support X) i) (rightEnd (support X) i)) :
      t ∈ Icc (-leftEnd (support Z) i) (rightEnd (support Z) i) := by
    obtain ⟨y,hy,hy'⟩ := coords_exists (normal i) (support X (normal i)) t
    have hyX := (side_iff hn (support_periodic X) hw i y hy).mpr (hy'.symm ▸ ht)
    have hyZ := ha y hyX hy
    have he : face (normal i) y = support Z (normal i) := by
      obtain ⟨u,hu,hu',hu''⟩ := support_max hc hz (normal i)
      exact le_antisymm (hu'' y hyZ) (by rw [← hu',hy];exact hs hu i)
    have hsub := path_subset_outer hc hz n hyZ
    rw [← hy']
    exact (side_iff hn (support_periodic Z)
      (fun _ => width_nonneg hc hz (turn_mem hn) (turn_mem hn) _) i y he).mp hsub
  have hl : -leftEnd (support X) i ≤ rightEnd (support X) i := by
    have hh := hw i
    rw [width_eq] at hh
    linarith
  rw [width_eq,width_eq]
  linarith only [(h _ ⟨le_rfl,hl⟩).1,(h _ ⟨hl,le_rfl⟩).2]

lemma clipped_width_sum (hn : 3 ≤ n) (hc : IsCompact Z) (hz : Z.Nonempty)
    (hs : Z ⊆ closedBall x r) :
    (∑ i : Fin n, width (support Z) i) ≤ r * pairing n unitDisk unitDisk := by
  have hper : Function.Periodic (shifted (support Z) x) (2*π) :=
    shifted_periodic (support_periodic Z) x
  have hbound (t) : shifted (support Z) x t ≤ r := by
    obtain ⟨z,hz,he,_⟩ := support_max hc hz t
    have h := hs hz
    rw [mem_closedBall,dist_eq_norm] at h
    rw [shifted,← he,← map_sub]
    exact (le_of_sq_le_sq (le_add_of_nonneg_left (sq_nonneg (tangent t (z-x))) |>.trans_eq
      (frame_norm t (z-x))) (norm_nonneg _)).trans h
  have h := width_symmetric hn (support_periodic unitDisk) hper
  have hu (θ) : support unitDisk θ = 1 := unit_support θ
  simp_rw [shifted_width hn,hu,one_mul] at h
  rw [h,pairing,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hu,mul_one]
  exact mul_le_mul_of_nonneg_right (hbound _)
    (width_nonneg disk_figure.compact disk_figure.nonempty (turn_mem hn) (turn_mem hn) _)

end Polygon.CornerRate
