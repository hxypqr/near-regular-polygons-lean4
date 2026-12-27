import Polygon.OrbitFactorHeat

/-! An actual numerical spectral threshold in a reference gap has
locally constant counting function on the marked vertex space. -/
noncomputable section
namespace Polygon.Tail
open Set Metric Filter Topology Real OrbitFactor OrbitMark

variable {n : ℕ} [NeZero n] {R : Body}

set_option maxHeartbeats 700000 in
theorem mark_gap (hn : 3 ≤ n) (hR : Regular n R) :
    Tendsto (fun x => gap (body hn hR x) R) (𝓝 (0:space n)) (𝓝 0) := by
  let A := marking hn hR
  have he : A.hull 0 = R.pts := by
    rw [hR.2,Orbit.Marking.hull]
    have hz : A.vertices 0 = vertex n := by
      funext i
      rw [Orbit.Marking.vertices,map_zero,add_zero]
    rw [hz]
  have ht : Tendsto (fun x : space n => A.bound * ‖x-0‖) (𝓝 0) (𝓝 0) := by
    simpa only [sub_zero,norm_zero,mul_zero] using (show Continuous (fun x : space n => A.bound * ‖x-0‖)
      by fun_prop).tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => gap_nonneg _ _) ?_
  filter_upwards [body_actual hn hR] with x hx
  have h : gap (body hn hR x) R ≤ hausdorffDist (body hn hR x).pts R.pts := by
    simpa only [show ⇑(IsometryEquiv.refl Plane) = id from rfl, Set.image_id] using gap_le (body hn hR x) R (IsometryEquiv.refl Plane)
  rw [hx,← he] at h
  exact h.trans (A.hull_bound x 0)

theorem mark_eigen (hn : 3 ≤ n) (hR : Regular n R) (j : ℕ) :
    Tendsto (fun x => eigen (body hn hR x) j) (𝓝 (0:space n)) (𝓝 (eigen R j)) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  exact Selection.spectral_continuity scaled_inclusion
    (P := fun i => body hn hR (u i)) ((mark_gap hn hR).comp hu) j

theorem count (hn : 3 ≤ n) (hR : Regular n R) (i : ℕ) :
    ∀ᶠ x in 𝓝 (0:space n), ∀ j : ℕ,
      gapHeight R i < eigen (body hn hR x) j ↔ gapCutoff R i ≤ j := by
  have hl : eigen R (gapIndex R i) < gapHeight R i :=
    lt_add_of_pos_right _ (gapRadius_pos R)
  have hu : gapHeight R i < eigen R (gapCutoff R i) :=
    lt_of_not_ge fun h => (lt_irrefl _) ((gapCutoff_iff R i _).mpr h)
  filter_upwards [(mark_eigen hn hR _).eventually (gt_mem_nhds hl),
    (mark_eigen hn hR _).eventually (lt_mem_nhds hu)] with x hx hy j
  constructor
  · intro hj
    exact le_of_not_gt fun h =>
      (hj.trans_le (eigen_ordered _ (Nat.le_of_lt_succ h))).not_ge (le_of_lt hx)
  · exact fun hj => lt_of_lt_of_le hy (eigen_ordered _ hj)

def above (K : Body) (t H : ℝ) :=
  4*π*t * ∑' j, if H < eigen K j then exp (-t*eigen K j) else 0

theorem above_zero (K : Body) (t : ℝ) : above K t 0 = U K t := by
  have h (j : ℕ) := (first_positive K).trans_le (eigen_ordered K (Nat.zero_le j))
  simp [above,U,heat,h]

theorem above_eq {K : Body} {m : ℕ} {t H : ℝ} (ht : 0 < t)
    (h : ∀ j, H < eigen K j ↔ m ≤ j) : above K t H = U K t - firstHeat K t m := by
  let f (j : ℕ) := if j < m then exp (-t*eigen K j) else 0
  have hf : HasSum f (∑ j ∈ Finset.range m, exp (-t*eigen K j)) := by
    have he : ∑ j ∈ Finset.range m, f j = ∑ j ∈ Finset.range m, exp (-t*eigen K j) :=
      Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun j hj => if_neg (fun h => hj (Finset.mem_range.mpr h))
  rw [above,U,firstHeat,heat,← mul_sub,← hf.tsum_eq,
    ← (heat_summable K ht).tsum_sub hf.summable]
  congr 1
  apply tsum_congr
  intro j
  by_cases he : j < m
  · simp [h,f,he,not_le.mpr he]
  · simp [h,f,he,le_of_not_gt he]

end Polygon.Tail
