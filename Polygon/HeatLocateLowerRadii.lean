import Polygon.CornerRateSteiner
import Polygon.Sandwich

/-! Physical contact estimates with explicit radii shared by varying convex bodies. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion CornerRate
variable {P : ℕ → Body} {K : Body}

namespace Lower

theorem common_radii (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0)) :
    ∃ c : Plane, ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ᶠ i in atTop,
      closedBall c r ⊆ (P i).pts ∧ (P i).pts ⊆ ball c R := by
  obtain ⟨c,r,R,hr,hR,hin,hout⟩ := body_radii K
  refine ⟨c,r/2,R+r/2,half_pos hr,by positivity,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hr))] with i hi
  change hausdorffDist (P i).pts K.pts < r/2 at hi
  constructor
  · intro z hz
    have hf : hausdorffDist (IsometryEquiv.refl Plane '' K.pts) (P i).pts < r/2 := by
      simpa only [show ⇑(IsometryEquiv.refl Plane) = id from rfl,image_id] using
        (show hausdorffDist K.pts (P i).pts < r/2 by rwa [hausdorffDist_comm])
    refine Selection.inner (half_pos hr) hf ?_
    exact fun x hx => ⟨x,hin (mem_closedBall.mpr ((dist_triangle x z c).trans
      ((add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hz)).trans_eq (add_halves r)))),rfl⟩
  intro z hz
  obtain ⟨y,hy,hzy⟩ := exists_dist_lt_of_hausdorffDist_lt hz hi
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (P i).nonempty K.nonempty
      (P i).compact.isBounded K.compact.isBounded)
  rw [mem_ball,add_comm]
  exact (dist_triangle _ y _).trans_lt (add_lt_add hzy (mem_ball.mp (hout hy)))

lemma retains_contacts {H : Set Plane} (hc : IsCompact H) (h0 : 0 ∈ H)
    {s : ℝ} (hs : 0 < s) (hi : (interior (erode K.pts s H)).Nonempty) :
    Retains K H s (contacts K (filled H) s) := by
  obtain ⟨c,h⟩ := hi
  rw [← filled_erode K H s] at h
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  apply Retains.of_intermediate (le_refl s) hc h0
  rw [← filled_erode K H s,contacts_capture (described K) (filled_figure hc h0) hs.le hin hr,
    filled_support hc h0]

def physicalAt (D : PlanarLaw) {S : Set ℝ} (he : Essential K S)
    {c : Plane} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hin : closedBall c r ⊆ K.pts)
    (hout : K.pts ⊆ ball c R) : PhysicalEstimate K S := by
  let C := max (2*R/r) (2/r)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/r) (le_max_right _ _)
  refine ⟨D.surface K,C,hC,fun H s => saturate (contacts K (filled H) s),?_,?_⟩
  · intro H hc h0
    apply he.approaches hc h0
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hn := ht.mul_const (boxRadius H)
    rw [zero_mul] at hn
    filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds (half_pos hr))]
      with s (hs : 0 < s) hsmall
    exact retains_contacts hc h0 hs (small_erode_inside (boxRadius_contains hc) hr hin hs hsmall.le)
  intro H hc h0 b hb hsub s hs ht
  have hl : s*b ≤ r/2 := by
    have hx := (mul_le_mul_of_nonneg_left (show 2/r ≤ C from le_max_right _ _)
      (mul_nonneg hs.le hb)).trans ht
    field_simp at hx ⊢
    linarith only [hx]
  have hi := small_erode_inside hsub hr hin hs hl
  have hV := (retains_contacts hc h0 hs hi).covers hc h0 hr hR hin hout hs hsub hl
  rw [saturated]
  constructor
  · intro x hx
    obtain ⟨t,htt,hh⟩ := hV.mono (by positivity) (show 2*R/r ≤ C from le_max_left _ _) x hx
    exact ⟨t,⟨_,htt,rfl⟩,hh⟩
  have hH := filled_figure hc h0
  have hz := subset_filled H h0
  obtain ⟨p,hp⟩ := hi
  rw [← filled_erode K H s] at hp
  obtain ⟨a,ha,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨B,hB,hbig⟩ := K.compact.isBounded.subset_ball_lt 0 p
  have hlo := D.areas.lower_bound (described K) hH hz hball ha hbig hB hs
  have hup := D.areas.upper_bound (described K) hH hz hball ha hbig hB hs
  have hlen : surfaceIntegral (D.surface K).ν H = crossArea K.pts (filled H) := by
    rw [← (D.surface K).formula _ hH,surfaceIntegral,surfaceIntegral,filled_support hc h0]
  rw [firstOrder,← hull K.convex,← filled_erode K H s,hlen]
  rw [normalOuter,filled_support hc h0] at hup
  exact ⟨by linarith only [hlo],hup⟩

end Lower
end Polygon.HeatSample

