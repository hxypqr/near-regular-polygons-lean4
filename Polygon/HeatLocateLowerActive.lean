import Polygon.HeatLocateLowerContinuity
import Polygon.HeatLocateLowerRadii

/-! A point outside the limiting outer body remains outside the approximating
outer bodies. This works along varying shapes and arbitrary vanishing scales. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion CornerRate
variable {P : ℕ → Body} {K : Body}

namespace Lower
variable {H : Set Plane} {A : ℕ → Set ℝ} {S : Set ℝ} {s : ℕ → ℝ}

lemma near (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝[>] 0)) (he : Essential K S)
    (hc : IsCompact H) (h0 : 0 ∈ H)
    (ha : ∀ᶠ i in atTop, Retains (P i) H (s i) (A i))
    {θ : ℝ} (hθ : θ ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ u ∈ saturate (A i), dist u θ < ε := by
  obtain ⟨x,hx,hh⟩ := he.omit hθ hε
  obtain ⟨c,r,_,hr,_,hin,_⟩ := body_radii K
  let y := fun t : ℝ => (1-t) • x + t • c
  have hy : Continuous y := by unfold y; fun_prop
  have hpre := (hy.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [show y 0 = x by simp [y]] at hpre
  obtain ⟨d,hd,hd',hy'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (hpre.eventually (K.compact.isClosed.isOpen_compl.mem_nhds hx)))).exists
  obtain ⟨a,ha₁,hout⟩ := Metric.isOpen_iff.mp K.compact.isClosed.isOpen_compl (y d) hy'
  have ht := h.add ((hs.mono_right nhdsWithin_le_nhds).mul_const (boxRadius H))
  rw [zero_mul,add_zero] at ht
  filter_upwards [hs.eventually self_mem_nhdsWithin,ha,ht.eventually (gt_mem_nhds (mul_pos hd hr)),
    h.eventually (gt_mem_nhds ha₁)] with i (hi : 0 < s i) hret hsmall hdist
  by_contra hnone
  have hyi : y d ∈ (P i).pts := by
    apply hret
    intro t hta
    have hz : face t x ≤ support K.pts t := hh t fun u hu =>
      not_lt.mp fun hl => hnone ⟨u,⟨t,hta,hu⟩,hl⟩
    have hb := mul_le_mul_of_nonneg_left
      ((le_norm_self _).trans (support_le hc ⟨_,h0⟩ t (boxRadius_contains hc))) hi.le
    have hu := support_diff K (P i) t
    rw [hausdorffDist_comm] at hu
    unfold y
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [hsmall,hb,hu,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hd'.le),
      mul_le_mul_of_nonneg_left (support_margin hr hin t) hd.le]
  obtain ⟨z,hz,hz'⟩ := exists_dist_lt_of_hausdorffDist_lt hyi hdist
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (P i).nonempty K.nonempty
      (P i).compact.isBounded K.compact.isBounded)
  exact hout (mem_ball.mpr (by rwa [dist_comm])) hz

lemma excluded (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝[>] 0)) (he : Essential K S)
    (hc : IsCompact H) (h0 : 0 ∈ H)
    (ha : ∀ᶠ i in atTop, Retains (P i) H (s i) (A i))
    {x : Plane} (hx : x ∉ normalOuter S H) :
    ∀ᶠ i in atTop, x ∉ normalOuter (saturate (A i)) H := by
  change ¬ ∀ t ∈ S, face t x ≤ support H t at hx
  push Not at hx
  obtain ⟨θ,hθ,hlt⟩ := hx
  have hf : Continuous (fun u => face u x) := by
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (support_continuous hc) hf) θ hlt
  filter_upwards [near h hs he hc h0 ha hθ hε] with i hi
  obtain ⟨u,hu,hd⟩ := hi
  intro hh
  exact (show support H u < face u x from hball (mem_ball.mpr hd)).not_ge (hh u hu)

lemma spill {r : ℝ}
    (ha : ∀ x ∉ normalOuter S H, ∀ᶠ i in atTop, x ∉ normalOuter (A i) H)
    (hb : ∀ᶠ s in atTop, normalOuter (A s) H ⊆ closedBall 0 r) :
    Tendsto (fun s => volume.real (normalOuter (A s) H \ normalOuter S H))
      atTop (𝓝 0) := by
  let E := fun s => normalOuter (A s) H \ normalOuter S H
  let B := closedBall (0:Plane) r
  let f := fun s => (E s).indicator (1 : Plane → ℝ)
  have he (s : ℕ) : MeasurableSet (E s) :=
    (normalOuter_closed _ _).measurableSet.diff (normalOuter_closed _ _).measurableSet
  have hi : Integrable (B.indicator (1:Plane → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have hm : ∀ᶠ s in atTop, AEStronglyMeasurable (f s) volume :=
    Eventually.of_forall fun s => aestronglyMeasurable_const.indicator (he s)
  have hbound : ∀ᶠ s in atTop, ∀ᵐ x ∂volume, ‖f s x‖ ≤ B.indicator 1 x := by
    filter_upwards [hb] with s hs
    filter_upwards with x
    by_cases hx : x ∈ E s
    · have hx' : x ∈ B := hs hx.1
      simp [f,indicator_of_mem hx,indicator_of_mem hx']
    rw [show f s x = 0 from indicator_of_notMem hx _,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun s => f s x) atTop (𝓝 0) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ normalOuter S H
    · exact Eventually.of_forall fun _ =>
        (indicator_of_notMem (show x ∉ E _ from fun h => h.2 hx) _).symm
    filter_upwards [ha x hx] with s hs
    exact (indicator_of_notMem (show x ∉ E s from fun h => hs h.1) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hbound hi hlim
  rw [integral_zero] at ht
  exact ht.congr fun s => integral_indicator_one (he s)

theorem area_upper {r : ℝ}
    (ha : ∀ x ∉ normalOuter S H, ∀ᶠ i in atTop, x ∉ normalOuter (A i) H)
    (hf : volume (normalOuter S H) ≠ ⊤)
    (hb : ∀ᶠ s in atTop, normalOuter (A s) H ⊆ closedBall 0 r)
    (b : ℝ) (hb' : volume.real (normalOuter S H) < b) :
    ∀ᶠ s in atTop, volume.real (normalOuter (A s) H) < b := by
  filter_upwards [hb,(spill ha hb).eventually (gt_mem_nhds (sub_pos.mpr hb'))] with s hs he
  let U := normalOuter (A s) H
  let V := normalOuter S H
  have hu : volume U ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top
    (measure_mono hs)
  have h := measureReal_sdiff_add_inter (μ:=volume)
    (s:=U) (t:=V) (normalOuter_closed S H).measurableSet hu
  have hi : volume.real (U ∩ V) ≤ volume.real V := measureReal_mono inter_subset_right hf
  change volume.real U < b
  change volume.real (U \ V) < b - volume.real V at he
  linarith only [h,hi,he]

end Lower
end Polygon.HeatSample

