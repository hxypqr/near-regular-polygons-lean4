import Polygon.OrbitSectorShift
import Polygon.OrbitSectorCaloric

/-! # The local heat equation implies the infinitesimal Gaussian mean law -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Construction Metric Capacity.Dirichlet
open scoped ContDiff
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {x : Plane} {F D : ℝ → Plane → ℝ} {t h C r B : ℝ} {f : Plane → ℝ}

private lemma bounded_comp (hf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) (h : ℝ) :
    Integrable (fun p => f (x + sqrt (2*h) • Free.V p)) standard := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have hc : Continuous (fun v => f (x + sqrt (2*h) • v)) := hf.comp (by fun_prop)
  exact (integrable_const (μ:=standard) B).mono'
    (hc.measurable.comp Free.measurable_V).aestronglyMeasurable (Eventually.of_forall fun _ => hb _)

theorem shift_mean (H : Envelope F)
    (hd : ∀ s > 0, ∀ y, HasDerivAt (fun r => F r y) (D s y) s)
    (ht : t ∈ Ioc (0:ℝ) 1) (hc : ContinuousAt (Function.uncurry D) (t,x))
    (hf : F t =ᶠ[𝓝 x] f) (hcf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun h => (Kernel.mean h (F (t-h)) x - Kernel.mean h f x)/h)
      (𝓝[>] 0) (𝓝 (-D t x)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  obtain ⟨A,hA⟩ := H.bound
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hf
  let C := ‖D t x‖+1
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨d,hd₁,hd₂⟩ := Metric.mem_nhds_iff.mp
    (hc.norm.eventually (gt_mem_nhds (show ‖D t x‖ < C by unfold C; linarith)))
  let R := min r d
  have hR : 0 < R := lt_min hr hd₁
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 t ∧ h < d ∧ t-h ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd₁)] with h (hh : 0 < h) ht' hd'
    exact ⟨⟨hh,ht'⟩,hd',sub_nonneg.mpr (le_of_lt ht'),by linarith [ht.2]⟩
  have hi : Tendsto (fun h => ∫ p, quotient F f t x h (Free.V p) ∂standard)
      (𝓝[>] 0) (𝓝 (∫ _ : Construction.Pair, -D t x ∂standard)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p => C + (4*max A B/R^2)*‖Free.V p‖^2) _ _
      ((integrable_const C).add (Free.second_integrable.const_mul _))
    · exact Eventually.of_forall fun p => shift_limit hd ht.1 hc hf _
    · filter_upwards [he] with h hh
      exact (((bounded_comp (H.spatial hh.2.2) (hA _ hh.2.2) x h).sub
        (bounded_comp hcf hb x h)).div_const h).aestronglyMeasurable
    filter_upwards [he] with h hh
    filter_upwards with p
    refine shift_bound hd hh.1 hR hC (fun y => (hA _ hh.2.2 y).trans (le_max_left A B))
      (fun y => (hb y).trans (le_max_right A B))
      (fun y hy => hr' (ball_subset_ball (min_le_left r d) hy)) ?_ _
    intro s hs y hy
    apply le_of_lt
    apply hd₂ (a:=(s,y))
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
    exact ⟨⟨by linarith [hh.2.1,hs.1],by linarith [hs.2]⟩,
      lt_of_lt_of_le hy (min_le_right r d)⟩
  rw [integral_const,probReal_univ,one_smul] at hi
  apply hi.congr'
  filter_upwards [he] with h hh
  unfold quotient Kernel.mean gauss
  rw [Free.scale _ (H.spatial hh.2.2).measurable _ hh.1.1,
    Free.scale _ hcf.measurable _ hh.1.1,integral_div,integral_sub
      (bounded_comp (H.spatial hh.2.2) (hA _ hh.2.2) x h) (bounded_comp hcf hb x h)]

theorem local_mean (H : Envelope F)
    (hd : ∀ s > 0, ∀ y, HasDerivAt (fun r => F r y) (D s y) s)
    (ht : t ∈ Ioc (0:ℝ) 1) (hc : ContinuousAt (Function.uncurry D) (t,x))
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (F t) y) (he : Strict.lap (F t) x = D t x) :
    Tendsto (fun h => (Kernel.mean h (F (t-h)) x - F t x)/h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,u,hu⟩ := local_test hf
  have h₁ := smooth_mem u
  obtain ⟨B,_,hB⟩ := bounded_compact h₁.cd.continuous h₁.cp
  have h₂ := shift_mean H hd ht hc hu h₁.cd.continuous hB
  have h₃ : Tendsto (fun h => (Kernel.mean h u.val x - u.val x)/h)
      (𝓝[>] 0) (𝓝 (Strict.lap u.val x)) := free_limit u x
  have h := h₂.add h₃
  rw [← lap_congr hu,he,neg_add_cancel] at h
  exact h.congr' (Eventually.of_forall fun s => by rw [← add_div,sub_add_sub_cancel,hu.eq_of_nhds])

end CornerRate.Sector
end Polygon
