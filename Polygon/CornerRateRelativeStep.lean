import Polygon.CornerRateMeasureLaw

/-! The relative isoperimetric estimate before the inradius is reached.
The finite-step estimate retains the full quadratic correction. -/

noncomputable section
namespace Polygon.CornerRate.MeasureLaw
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {K : Body} {H : Set Plane} {s t r R : ℝ} {c : Plane}

variable (P : MeasureLaw)
include P

lemma step_bound (hK : Described K) (hH : Figure H) (h0 : 0 ∈ H)
    (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r)
    (hout : K.pts ⊆ ball c R) (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) :
    volume.real (erode K.pts s H) ≤ volume.real (erode K.pts t H) +
      (t-s)*crossArea K.pts H - (t^2-s^2)*volume.real H + (t-s)^2*outerCost R r H := by
  rcases hst.eq_or_lt with h|h
  · subst t; simp
  let T := contacts K H t
  let E := erode K.pts t H
  let W := normalOuter T H
  let Y := erode K.pts s H
  have ht := hs.trans hst
  have hd := sub_nonneg.mpr hst
  have he : Figure E := erode_figure K h0 ⟨c,hin (mem_closedBall_self hr.le)⟩
  have hy : Figure Y := erode_figure K h0
    (he.nonempty.mono (erode_nested hH h0 hs hst))
  have hT : normalOuter T E = E := contacts_represent hK hH ht hin hr
  have hcov : Covers (R/r) T := contacts_cover hK hH h0 ht hin hr hout hR
  have hw : Figure W := hH.outer hcov (div_pos hR hr)
  have hle (θ : ℝ) (hθ : θ ∈ T) :
      support Y θ ≤ support E θ + (t-s)*support W θ := by
    obtain ⟨x,hx,hx',_⟩ := support_max hy.compact hy.nonempty θ
    rw [← hx',show support E θ = support K.pts θ - t*support H θ from hθ,
      show support W θ = support H θ from hH.support_outer hθ]
    linarith only [erode_half (K:=K) (s:=s) hH x hx θ]
  have hd' := sub_pos.mpr h
  have hsub : Y ⊆ E + (t-s) • W := by
    intro z hz
    apply sum_by_normals he (hw.smul _) hT
      (scaled_normals hw (hH.represented_outer T) hd')
    intro θ hθ
    rw [hw.support_scaled hd]
    exact (hy.bound θ z hz).trans (hle θ hθ)
  have hsum := measureReal_mono hsub ((he.add (hw.smul _)).compact.measure_ne_top (μ:=volume))
  rw [P.polynomial he hw hd,show crossArea E W = crossArea E H from P.cross_outer he hH hw hT]
    at hsum
  have hsub' : E + t • H ⊆ K.pts := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
    obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hy
    exact hx u hu
  have hm := P.polynomial.mono (he.add (hH.smul _)) (figure_body K) hH hsub'
  rw [P.polynomial.additive he (hH.smul _) hH,P.polynomial.scale hH hH ht,crossArea_self hH]
    at hm
  have hu : volume.real W ≤ outerCost R r H := hcov.area (div_pos hR hr)
    hH.compact hH.nonempty (boxRadius_nonneg _) (boxRadius_contains hH.compact)
  change volume.real Y ≤ volume.real E + _ - _ + _
  linarith only [hsum,mul_le_mul_of_nonneg_left hm hd,mul_le_mul_of_nonneg_left hu
    (sq_nonneg (t-s)),mul_nonneg (sq_nonneg (t-s))
    (show 0 ≤ volume.real H from measureReal_nonneg)]

theorem relative (hH : Figure H) (h0 : 0 ∈ H) (ht : 0 < t)
    (hi : (interior (erode K.pts t H)).Nonempty) :
    area K - t*crossArea K.pts H + t^2*volume.real H ≤ volume.real (erode K.pts t H) := by
  obtain ⟨c,hc⟩ := hi
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,hR,hout⟩ := K.compact.isBounded.subset_ball_lt 0 c
  have hz : erode K.pts 0 H = K.pts := by
    apply Subset.antisymm (erode_subset _ h0 _)
    exact fun x hx y _ => by simpa using hx
  let f := fun s => volume.real (erode K.pts s H) - s^2 * volume.real H
  have h := mesh_limit (f:=f) (L:=crossArea K.pts H) (C:=outerCost R r H) ht (by
    intro x y hs hsy hyt
    have he := P.step_bound (described K) hH h0 (hin.trans (erode_nested hH h0 (hs.trans hsy)
      hyt)) hr hout hR hs hsy
    dsimp only [f]
    linarith only [he])
  dsimp only [f] at h
  rw [hz] at h
  unfold area
  linarith only [h]

end Polygon.CornerRate.MeasureLaw
