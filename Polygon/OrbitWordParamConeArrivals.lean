import Polygon.OrbitWordParamConeGrazingSheets
import Polygon.OrbitWordParamConeRetardedMeas

/-! # A fixed, finite list of direct rays at the reference time -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector CornerRate.Angle.Geometric

namespace Slab
variable {x : Rays}

def lit (x : Rays) : Finset ℤ := by
  classical
  exact (sheets (π/x.1.1) (π*x.1.2/x.1.1)).filter (visible x)

lemma mem_lit (hw : 0 < x.1.1) (i : ℤ) : i ∈ lit x ↔ visible x i := by
  classical
  rw [lit,Finset.mem_filter]
  refine ⟨And.right,fun hi => ⟨image_angle_mem hw ?_,hi⟩⟩
  rw [imageAngle_eq hw]
  exact hi

def arrivals (x : Rays) (T : ℝ) : Finset ℤ :=
  (lit x).filter fun i => distanceAt x i = T

lemma mem_arrivals (hw : 0 < x.1.1) (i : ℤ) :
    i ∈ arrivals x T ↔ visible x i ∧ distanceAt x i = T := by
  rw [arrivals,Finset.mem_filter,mem_lit hw]

lemma distance_smooth (x : Rays) (i : ℤ) (hd : 0 < distanceAt x i) :
    ContDiffAt ℝ ∞ (fun y => distanceAt y i) x := by
  unfold distanceAt imageDistance at *
  apply ContDiffAt.sqrt
  · unfold angleAt
    fun_prop
  exact (sqrt_pos.mp hd).ne'

lemma stable_arrivals (hw : 0 < x.1.1) (ht : 0 < T) :
    ∀ᶠ z in 𝓝 x, ∀ i ∈ arrivals x T, visible z i ∧ T/2 < distanceAt z i ∧
      distanceAt z i < 2*T := by
  rw [Filter.eventually_all_finset]
  intro i hi
  obtain ⟨hv,he⟩ := (mem_arrivals hw i).mp hi
  have hc : Continuous (fun z : Rays => |angleAt z i|) := by unfold angleAt;fun_prop
  have hd : Continuous (fun z => distanceAt z i) := by
    unfold distanceAt imageDistance angleAt
    fun_prop
  filter_upwards [(hc.tendsto x).eventually (eventually_lt_nhds hv),
    (hd.tendsto x).eventually (eventually_gt_nhds (show T/2 < distanceAt x i by linarith)),
    (hd.tendsto x).eventually (eventually_lt_nhds (show distanceAt x i < 2*T by linarith))]
    with z hz h₁ h₂ using ⟨hz,h₁,h₂⟩

lemma nonarrival_gap (h : x.2.1+x.2.2 ≠ T) (hw : 0 < x.1.1) (hr : 0 < x.2.1) (hs : 0 < x.2.2) :
    ∃ (S : Finset ℤ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ z in 𝓝 x, 0 < z.1.1 ∧ 0 < z.2.1 ∧
      0 < z.2.2 ∧ ρ < |z.2.1+z.2.2-T| ∧
      ∀ j, visible z j → j ∈ S ∧ (j ∉ arrivals x T → ρ < |distanceAt z j-T|) := by
  obtain ⟨S,_,hS⟩ := finite_labels x hw
  have hg : ∀ᶠ y in 𝓝 (x,(0:ℝ)), ∀ j ∈ S, j ∉ arrivals x T → visible y.1 j →
      y.2 < |distanceAt y.1 j-T| := by
    rw [Filter.eventually_all_finset]
    intro j _
    by_cases ha : j ∈ arrivals x T
    · exact Eventually.of_forall fun _ h => (h ha).elim
    rcases lt_or_ge π |angleAt x j| with hj|hj
    · have hc : Continuous (fun y : Rays × ℝ => |angleAt y.1 j|) := by unfold angleAt;fun_prop
      filter_upwards [(hc.tendsto (x,0)).eventually (eventually_gt_nhds hj)]
        with y hy _ hv using (not_lt.mpr hy.le hv).elim
    have hd : distanceAt x j ≠ T := by
      rcases hj.eq_or_lt with he|he
      · rw [distanceAt,grazing_distance hr hs he]
        exact h
      exact fun h₁ => ha ((mem_arrivals hw j).mpr ⟨he,h₁⟩)
    have hc : Continuous (fun y : Rays × ℝ => |distanceAt y.1 j-T|-y.2) := by
      unfold distanceAt angleAt imageDistance
      fun_prop
    have hp : 0 < |distanceAt x j-T| - 0 := by
      rw [sub_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr hd)
    filter_upwards [(hc.tendsto (x,0)).eventually (eventually_gt_nhds hp)]
      with y hy _ _ using sub_pos.mp hy
  have hc : Continuous (fun y : Rays × ℝ => |y.1.2.1+y.1.2.2-T|-y.2) := by fun_prop
  have hp : 0 < |x.2.1+x.2.2-T|-0 := by
    rw [sub_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr h)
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
  exact ⟨hw,hr,hs,sub_pos.mp he.2,fun j hj => ⟨hz j hj,fun ha => he.1 j (hz j hj) ha hj⟩⟩


end Slab


end Polygon.Transfer.NormalForm.Cone
