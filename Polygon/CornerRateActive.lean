import Polygon.CornerRateSurface

/-! Upper semicontinuity of the circumscribed area for the active
normal sets in small erosions. The active sets need not be nested.
Approximating each limiting direction suffices. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {H : Set Plane} {S : Set ℝ} {A : ℝ → Set ℝ} {C r : ℝ}

def Approaches (A : ℝ → Set ℝ) (S : Set ℝ) : Prop :=
  ∀ θ ∈ S, ∃ a : ℝ → ℝ, Tendsto a (𝓝[>] 0) (𝓝 θ) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), a s ∈ A s

def Covers (C : ℝ) (S : Set ℝ) : Prop :=
  ∀ x : Plane, x ≠ 0 → ∃ θ ∈ S, ‖x‖ ≤ C * face θ x

lemma normalOuter_closed (S : Set ℝ) (H : Set Plane) : IsClosed (normalOuter S H) := by
  have he : normalOuter S H = ⋂ t ∈ S, {x | face t x ≤ support H t} := by
    ext x
    simp [normalOuter]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (face _).continuous_of_finiteDimensional continuous_const

lemma Covers.enclosure (hv : Covers C S) (hC : 0 < C)
    (hc : IsCompact H) (hne : H.Nonempty) (hr : 0 ≤ r) (hs : H ⊆ closedBall 0 r) :
    normalOuter S H ⊆ closedBall 0 (C*r) := by
  intro x hx
  by_cases hz : x = 0
  · subst x; exact mem_closedBall_self (by positivity)
  obtain ⟨θ,hθ,hx'⟩ := hv x hz
  rw [mem_closedBall,dist_zero_right]
  exact hx'.trans (mul_le_mul_of_nonneg_left
    ((hx θ hθ).trans ((le_norm_self _).trans (support_le hc hne θ hs))) hC.le)

lemma area_ball (hr : 0 ≤ r) :
    volume.real (closedBall (0:Plane) r) =
      r^2 * volume.real (closedBall (0:Plane) 1) := by
  rw [Measure.real_def,Measure.real_def,Measure.addHaar_closedBall _ _ hr,
    Measure.addHaar_closedBall _ _ zero_le_one,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Plane]

lemma Covers.area (hv : Covers C S) (hC : 0 < C)
    (hc : IsCompact H) (hne : H.Nonempty) (hr : 0 ≤ r) (hs : H ⊆ closedBall 0 r) :
    volume.real (normalOuter S H) ≤
      (C^2 * volume.real (closedBall (0:Plane) 1))*r^2 := by
  refine (measureReal_mono (hv.enclosure hC hc hne hr hs)
    (isCompact_closedBall _ _).measure_ne_top).trans_eq ?_
  rw [area_ball (by positivity)]
  ring

lemma Approaches.excluded (ha : Approaches A S) (hc : IsCompact H) (x : Plane)
    (hx : x ∉ normalOuter S H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), x ∉ normalOuter (A s) H := by
  change ¬ ∀ t ∈ S, face t x ≤ support H t at hx
  push Not at hx
  obtain ⟨θ,hθ,hlt⟩ := hx
  obtain ⟨a,ht,hm⟩ := ha θ hθ
  have hf : Continuous (fun u => face u x) := by
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop
  have h := ((support_continuous hc).continuousAt.tendsto.comp ht).eventually_lt
    (hf.continuousAt.tendsto.comp ht) hlt
  filter_upwards [hm,h] with s hs hb h'
  exact hb.not_ge (h' _ hs)

lemma Approaches.spill (ha : Approaches A S) (hc : IsCompact H)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), normalOuter (A s) H ⊆ closedBall 0 r) :
    Tendsto (fun s => volume.real (normalOuter (A s) H \ normalOuter S H))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let E := fun s => normalOuter (A s) H \ normalOuter S H
  let B := closedBall (0:Plane) r
  let f := fun s => (E s).indicator (1 : Plane → ℝ)
  have he (s : ℝ) : MeasurableSet (E s) :=
    (normalOuter_closed _ _).measurableSet.diff (normalOuter_closed _ _).measurableSet
  have hi : Integrable (B.indicator (1:Plane → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f s) volume :=
    Eventually.of_forall fun s => aestronglyMeasurable_const.indicator (he s)
  have hbound : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume, ‖f s x‖ ≤ B.indicator 1 x := by
    filter_upwards [hb] with s hs
    filter_upwards with x
    by_cases hx : x ∈ E s
    · have hx' : x ∈ B := hs hx.1
      simp [f,indicator_of_mem hx,indicator_of_mem hx']
    rw [show f s x = 0 from indicator_of_notMem hx _,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun s => f s x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ normalOuter S H
    · exact Eventually.of_forall fun _ =>
        (indicator_of_notMem (show x ∉ E _ from fun h => h.2 hx) _).symm
    filter_upwards [ha.excluded hc x hx] with s hs
    exact (indicator_of_notMem (show x ∉ E s from fun h => hs h.1) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hbound hi hlim
  rw [integral_zero] at ht
  exact ht.congr fun s => integral_indicator_one (he s)

theorem Approaches.upper (ha : Approaches A S) (hc : IsCompact H)
    (hf : volume (normalOuter S H) ≠ ⊤)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), normalOuter (A s) H ⊆ closedBall 0 r)
    (b : ℝ) (hb' : volume.real (normalOuter S H) < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), volume.real (normalOuter (A s) H) < b := by
  filter_upwards [hb,(ha.spill hc hb).eventually (gt_mem_nhds (sub_pos.mpr hb'))] with s hs he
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

end Polygon.CornerRate
