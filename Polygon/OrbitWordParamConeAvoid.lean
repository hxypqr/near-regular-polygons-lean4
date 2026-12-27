import Polygon.OrbitWordParamConeCritical

/-! # Stable noncritical windows avoiding every geometrical arrival, even at a grazing sheet -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Sector

lemma grazing_distance (hr : 0 < r) (hs : 0 < s) (hψ : |ψ| = π) :
    imageDistance r s ψ = r+s := by
  have hc : cos ψ = -1 := by rw [←cos_abs,hψ,cos_pi]
  rw [imageDistance,hc,show r^2+s^2-2*r*s*(-1) = (r+s)^2 by ring]
  exact sqrt_sq (add_pos hr hs).le

variable {x : Rays}

def Avoids (x : Rays) (T : ℝ) :=
  x.2.1+x.2.2 ≠ T ∧ ∀ j, visible x j → distanceAt x j ≠ T

lemma Avoids.gap (h : Avoids x T) (hw : 0 < x.1.1) (hr : 0 < x.2.1) (hs : 0 < x.2.2) :
    ∃ (S : Finset ℤ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ z in 𝓝 x, 0 < z.1.1 ∧ 0 < z.2.1 ∧
      0 < z.2.2 ∧ ρ < |z.2.1+z.2.2-T| ∧
      ∀ j, visible z j → j ∈ S ∧ ρ < |distanceAt z j-T| := by
  obtain ⟨S,_,hS⟩ := finite_labels x hw
  have hg : ∀ᶠ y in 𝓝 (x,(0:ℝ)), ∀ j ∈ S, visible y.1 j →
      y.2 < |distanceAt y.1 j-T| := by
    rw [Filter.eventually_all_finset]
    intro j _
    rcases lt_or_ge π |angleAt x j| with hj|hj
    · have hc : Continuous (fun y : Rays × ℝ => |angleAt y.1 j|) := by unfold angleAt;fun_prop
      filter_upwards [(hc.tendsto (x,0)).eventually (eventually_gt_nhds hj)]
        with y hy hv using (not_lt.mpr hy.le hv).elim
    have hd : distanceAt x j ≠ T := by
      rcases hj.eq_or_lt with he|he
      · rw [distanceAt,grazing_distance hr hs he]
        exact h.1
      exact h.2 j he
    have hc : Continuous (fun y : Rays × ℝ => |distanceAt y.1 j-T|-y.2) := by
      unfold distanceAt angleAt imageDistance
      fun_prop
    have hp : 0 < |distanceAt x j-T| - 0 := by
      rw [sub_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr hd)
    filter_upwards [(hc.tendsto (x,0)).eventually (eventually_gt_nhds hp)]
      with y hy _ using sub_pos.mp hy
  have hc : Continuous (fun y : Rays × ℝ => |y.1.2.1+y.1.2.2-T|-y.2) := by fun_prop
  have hp : 0 < |x.2.1+x.2.2-T|-0 := by
    rw [sub_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr h.1)
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg.and ((hc.tendsto (x,0)).eventually (eventually_gt_nhds hp)))
  have hw' : Continuous (fun z : Rays => z.1.1) := by fun_prop
  have hr' : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have hs' : Continuous (fun z : Rays => z.2.2) := by fun_prop
  refine ⟨S,d/2,half_pos hd,?_⟩
  filter_upwards [hS,Metric.ball_mem_nhds x hd,
    (hw'.tendsto x).eventually (eventually_gt_nhds hw),
    (hr'.tendsto x).eventually (eventually_gt_nhds hr),
    (hs'.tendsto x).eventually (eventually_gt_nhds hs)] with z hz ht hw hr hs
  have he := hh (z,d/2) (by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨Metric.mem_ball.mp ht,by
      rw [dist_zero_right,Real.norm_of_nonneg (half_pos hd).le]
      exact half_lt_self hd⟩)
  exact ⟨hw,hr,hs,sub_pos.mp he.2,fun j hj => ⟨hz j hj,he.1 j (hz j hj) hj⟩⟩


end Polygon.Transfer.NormalForm.Cone
