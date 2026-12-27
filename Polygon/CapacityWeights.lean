import Mathlib

/-! Replacing the average squared gradient on a narrow strip by the
strictly positive limiting squared normal derivative. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Set MeasureTheory
open scoped Topology

variable {a b : ℝ}

theorem weight_error {f w q : ℝ → ℝ} {δ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hw : ContinuousOn w (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hδ : ∀ x ∈ Icc a b, |q x - w x| ≤ δ * w x) :
    |(∫ x in a..b, q x * f x) - (∫ x in a..b, w x * f x)| ≤
      δ * (∫ x in a..b, w x * f x) := by
  have hi : IntervalIntegrable (fun x => q x * f x) volume a b := (hq.mul hf).intervalIntegrable_of_Icc hab (μ := volume)
  have hj : IntervalIntegrable (fun x => w x * f x) volume a b := (hw.mul hf).intervalIntegrable_of_Icc hab (μ := volume)
  rw [← intervalIntegral.integral_sub hi hj,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hi.sub hj).abs (hj.const_mul δ) ?_)
  intro x hx
  rw [← sub_mul,abs_mul,abs_of_nonneg (hn x hx),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hδ x hx) (hn x hx)

theorem weights_limit {F w : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {m : ℝ} (hab : a ≤ b)
    (hF : ∀ᶠ i in atTop, ContinuousOn (F i) (Icc a b) ∧ ∀ x ∈ Icc a b, 0 ≤ F i x)
    (hw : ∀ᶠ i in atTop, ContinuousOn (w i) (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < q x)
    (hu : TendstoUniformlyOn w q atTop (Icc a b))
    (ht : Tendsto (fun i => ∫ x in a..b, w i x * F i x) atTop (𝓝 m)) :
    Tendsto (fun i => ∫ x in a..b, q x * F i x) atTop (𝓝 m) := by
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hq
  have hpos := hp y hy
  let B := |m|+1
  have hB : 0 < B := by unfold B; positivity
  have hmB : m < B := by unfold B; linarith [le_abs_self m]
  have hd : Tendsto (fun i => (∫ x in a..b, q x * F i x) -
      (∫ x in a..b, w i x * F i x)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε/B
    have hδ : 0 < δ := div_pos hε hB
    filter_upwards [hF,hw,ht.eventually_lt_const hmB,
      Metric.tendstoUniformlyOn_iff.mp hu (min (q y/2) (δ*(q y/2)))
        (by positivity)] with i hi hw' hb' hu'
    rw [Real.dist_eq,sub_zero]
    have he (x : ℝ) (hx : x ∈ Icc a b) : |q x - w i x| ≤ δ * w i x := by
      have h := hu' x hx
      rw [Real.dist_eq,lt_min_iff] at h
      have hm' : q y ≤ q x := hm hx
      have hl : q y/2 ≤ w i x := by linarith [(abs_lt.mp h.1).2]
      exact h.2.le.trans (mul_le_mul_of_nonneg_left hl hδ.le)
    refine lt_of_le_of_lt (weight_error hab hi.1 hi.2 hw' hq he)
      ((mul_lt_mul_of_pos_left hb' hδ).trans_eq ?_)
    exact div_mul_cancel₀ _ hB.ne'
  simpa only [sub_add_cancel,zero_add] using hd.add ht

end Polygon.Capacity.Side
