import Polygon.CornerRateTwoBody
import Polygon.CornerRateMesh

/-! Two-sided finite-scale area estimates for arbitrary convex
erosions. The lower estimate comes from a mesh of intermediate
times. Only the upper estimate needs the last contact set. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {K : Body} {H : Set Plane} {s t r R : ℝ} {c : Plane}

def outerCost (R r : ℝ) (H : Set Plane) :=
  ((R/r)^2 * volume.real (closedBall (0:Plane) 1)) * boxRadius H ^ 2

lemma positive_erode (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r)
    (h0 : 0 ∈ H) : 0 < volume.real (erode K.pts t H) := by
  have hf := erode_figure K h0 ⟨c,hin (mem_closedBall_self hr.le)⟩
  exact ENNReal.toReal_pos
    ((measure_closedBall_pos volume c hr).trans_le (measure_mono hin)).ne'
    hf.compact.measure_ne_top

namespace PlaneAreas
variable (P : PlaneAreas)
include P

lemma step_bound (hK : Described K) (hH : Figure H) (h0 : 0 ∈ H)
    (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r)
    (hout : K.pts ⊆ ball c R) (hR : 0 < R) (hs : 0 ≤ s) (hst : s ≤ t) :
    volume.real (erode K.pts s H) ≤ volume.real (erode K.pts t H) +
      (t-s)*crossArea K.pts H + (t-s)^2*outerCost R r H := by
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
  have hz : 0 ∈ W := hH.inside_outer T h0
  have hle (θ : ℝ) (hθ : θ ∈ T) :
      support Y θ ≤ support E θ + (t-s)*support W θ := by
    obtain ⟨x,hx,hx',_⟩ := support_max hy.compact hy.nonempty θ
    rw [← hx',show support E θ = support K.pts θ - t*support H θ from hθ,
      show support W θ = support H θ from hH.support_outer hθ]
    linarith only [erode_half (K:=K) (s:=s) hH x hx θ]
  have hsum := P.volume_sum he hw hy (positive_erode hin hr h0) hz hd hT
    (hH.represented_outer T) hle
  rw [P.polynomial he hw hd,show crossArea E W = crossArea E H from P.cross_eq he hH hw hT]
    at hsum
  have hm := P.polynomial.mono he (figure_body K) hH (erode_subset K h0 t)
  have hu : volume.real W ≤ outerCost R r H := hcov.area (div_pos hR hr)
    hH.compact hH.nonempty (boxRadius_nonneg _) (boxRadius_contains hH.compact)
  exact hsum.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hd))
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))

lemma lower_bound (hK : Described K) (hH : Figure H) (h0 : 0 ∈ H)
    (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r)
    (hout : K.pts ⊆ ball c R) (hR : 0 < R) (ht : 0 < t) :
    area K ≤ volume.real (erode K.pts t H) + t * crossArea K.pts H := by
  have hz : erode K.pts 0 H = K.pts := by
    apply Subset.antisymm (erode_subset _ h0 _)
    exact fun x hx y _ => by simpa using hx
  have h := mesh_limit (f:=fun s => volume.real (erode K.pts s H)) (L:=crossArea K.pts H)
    (C:=outerCost R r H) ht (fun _ y hs hsy hyt =>
      P.step_bound hK hH h0 (hin.trans (erode_nested hH h0 (hs.trans hsy) hyt))
        hr hout hR hs hsy)
  rwa [hz] at h

lemma upper_bound (hK : Described K) (hH : Figure H) (h0 : 0 ∈ H)
    (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r)
    (hout : K.pts ⊆ ball c R) (hR : 0 < R) (ht : 0 < t) :
    volume.real (erode K.pts t H) - area K + t * crossArea K.pts H ≤
      t^2 * volume.real (normalOuter (contacts K H t) H) := by
  have he := erode_figure K h0 ⟨c,hin (mem_closedBall_self hr.le)⟩
  have hw := hH.outer (contacts_cover hK hH h0 ht.le hin hr hout hR) (div_pos hR hr)
  apply P.upper (figure_body K) he hH hw ht.le (contacts_represent hK hH ht.le hin hr)
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hb
    exact ha y hy
  intro θ hθ
  exact (eq_sub_iff_add_eq.mp hθ).symm

end PlaneAreas
end Polygon.CornerRate
