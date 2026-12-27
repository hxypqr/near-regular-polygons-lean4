import Polygon.OrbitSectorLocal

/-! # Estimating a time shift after a Brownian increment -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Construction Metric Capacity.Dirichlet
open scoped ContDiff

variable {x : Plane} {F D : ℝ → Plane → ℝ} {t h C r B : ℝ} {f : Plane → ℝ}

def quotient (F : ℝ → Plane → ℝ) (f : Plane → ℝ) (t : ℝ) (x : Plane) (h : ℝ) (v : Plane) :=
  (F (t-h) (x + sqrt (2*h) • v) - f (x + sqrt (2*h) • v))/h

lemma time_shift (hd : ∀ s > 0, ∀ y, HasDerivAt (fun r => F r y) (D s y) s)
    (hh : h ∈ Ioo 0 t) (y : Plane) :
    ∃ s ∈ Ioo (t-h) t, (F (t-h) y - F t y)/h = -D s y := by
  have hp : 0 < t-h := by linarith [hh.2]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun r => F r y) (fun r => D r y)
    (sub_lt_self t hh.1) (fun z hz => (hd z (hp.trans_le hz.1) y).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hp.trans hz.1) y)
  refine ⟨s,hs,?_⟩
  rw [he,sub_sub_cancel,← neg_div,neg_sub]

lemma shift_limit (hd : ∀ s > 0, ∀ y, HasDerivAt (fun r => F r y) (D s y) s)
    (ht : 0 < t) (hc : ContinuousAt (Function.uncurry D) (t,x))
    (hf : F t =ᶠ[𝓝 x] f) (v : Plane) :
    Tendsto (fun h => quotient F f t x h v) (𝓝[>] 0) (𝓝 (-D t x)) := by
  have hy : Tendsto (fun h : ℝ => x+sqrt (2*h) • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun h : ℝ => x+sqrt (2*h) • v) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),hy.eventually hf,
    (Metric.tendsto_nhds.mp hy δ hδ)] with h hh h' h'' he hy'
  obtain ⟨s,hs,hs'⟩ := time_shift hd ⟨hh,h'⟩ (x+sqrt (2*h) • v)
  rw [quotient,← he,hs',dist_neg_neg]
  apply hδ' (x:=(s,x+sqrt (2*h) • v))
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
  exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hy'⟩

lemma shift_bound (hd : ∀ s > 0, ∀ y, HasDerivAt (fun r => F r y) (D s y) s)
    (hh : h ∈ Ioo 0 t) (hr : 0 < r) (hC : 0 ≤ C)
    (hb : ∀ y, ‖F (t-h) y‖ ≤ B) (hf : ∀ y, ‖f y‖ ≤ B)
    (hl : ∀ y ∈ ball x r, F t y = f y)
    (hd' : ∀ s ∈ Ioo (t-h) t, ∀ y ∈ ball x r, ‖D s y‖ ≤ C) (v : Plane) :
    ‖quotient F f t x h v‖ ≤ C + (4*B/r^2)*‖v‖^2 := by
  have hb' : 0 ≤ B := (norm_nonneg _).trans (hf x)
  have hh' := hh.1
  let z := x + sqrt (2*h) • v
  change ‖(F (t-h) z - f z)/h‖ ≤ _
  by_cases hz : z ∈ ball x r
  · obtain ⟨s,hs,hs'⟩ := time_shift hd hh z
    rw [← hl z hz,hs',norm_neg]
    exact (hd' s hs z hz).trans (le_add_of_nonneg_right (by positivity))
  have hm : r^2 ≤ (2*h)*‖v‖^2 := by
    have he : r ≤ dist z x := le_of_not_gt hz
    rw [dist_eq_norm,show z-x = sqrt (2*h) • v by simp [z],norm_smul,
      Real.norm_of_nonneg (sqrt_nonneg _)] at he
    have ht' := pow_le_pow_left₀ hr.le he 2
    rwa [mul_pow,sq_sqrt (by positivity : 0 ≤ 2*h)] at ht'
  apply le_add_of_nonneg_of_le hC
  rw [norm_div,Real.norm_of_nonneg hh'.le]
  apply le_trans (div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add (hb z) (hf z))) hh'.le)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hm hb']

end CornerRate.Sector
end Polygon
