import Polygon.OrbitHexWaveConeIntegral

/-! Actual front limit of the singular cone integral. The only angular
condition is that the incoming and outgoing rays are strictly diffractive. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real MeasureTheory Set Filter Topology Metric Transfer

def angularFactor (A B κ q : ℝ) :=
  let H := cosh (arcosh (1+q) / κ)
  (sin (A+B)/(H-cos (A+B)) + sin (A-B)/(H-cos (A-B))) / √(2+q)

variable {A B : ℝ} (κ : ℝ)

lemma angular_continuous (h : cos A ≠ cos B) : ContinuousAt (angularFactor A B κ) 0 := by
  have hd : (1 - cos (A+B))*(1 - cos (A-B)) ≠ 0 := by
    rw [denominator]
    exact pow_ne_zero _ (sub_ne_zero.mpr h)
  let H := fun q : ℝ => cosh (arcosh (1+q) / κ)
  have hH : ContinuousAt H 0 := by
    have ht : ContinuousAt (fun q : ℝ => arcosh (1+q)) 0 := by
      unfold arcosh
      exact ContinuousAt.log (by fun_prop) (by simp)
    exact continuous_cosh.continuousAt.comp (ht.div_const _)
  refine ContinuousAt.div (ContinuousAt.add
    (continuousAt_const.div (hH.sub continuousAt_const) ?_)
    (continuousAt_const.div (hH.sub continuousAt_const) ?_))
    (ContinuousAt.sqrt (by fun_prop)) ?_
  · simpa only [add_zero,arcosh_zero,zero_div,cosh_zero] using left_ne_zero_of_mul hd
  · simpa only [add_zero,arcosh_zero,zero_div,cosh_zero] using right_ne_zero_of_mul hd
  · norm_num

def integral (A B κ u : ℝ) :=
  ∫ v in Ioc (0:ℝ) 1, weight v * angularFactor A B κ (u*v)

lemma integral_continuous (h : cos A ≠ cos B) : ContinuousAt (integral A B κ) 0 := by
  let F := angularFactor A B κ
  have hc : ContinuousAt F 0 := angular_continuous κ h
  let D := ‖F 0‖ + 1
  have hu : ∀ᶠ q in 𝓝 (0:ℝ), ‖F q‖ < D :=
    hc.norm.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hu
  unfold integral
  refine continuousAt_of_dominated (bound:=fun v => weight v * D) ?_ ?_
    (density.1.mul_const D) ?_
  · exact Eventually.of_forall fun u => by
      apply Measurable.aestronglyMeasurable
      unfold weight angularFactor arcosh
      fun_prop
  · filter_upwards [ball_mem_nhds (0:ℝ) hd] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' : ‖v‖ ≤ 1 := by rw [Real.norm_of_nonneg hv.1.le];exact hv.2
    have ht : u*v ∈ ball 0 δ := by
      rw [mem_ball,dist_zero_right,norm_mul]
      rw [mem_ball,dist_zero_right] at hu
      exact (mul_le_of_le_one_right (norm_nonneg _) hv').trans_lt hu
    have hw : 0 ≤ weight v := by unfold weight;positivity
    rw [norm_mul,Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (show ‖F (u*v)‖ < D from hδ ht).le hw
  · filter_upwards with v
    have hv : ContinuousAt F ((0:ℝ) * v) := by simpa using hc
    exact continuousAt_const.mul (hv.comp (f:=fun x => x*v) (by fun_prop))

lemma at_front (h : cos A ≠ cos B) :
    integral A B κ 0 = π * ((-2 * sin A / (cos A - cos B)) / √2) := by
  simp only [integral,zero_mul,angularFactor,add_zero,arcosh_zero,zero_div,cosh_zero]
  rw [integral_mul_const,density.2,angular A B h]

def coefficient (n : ℕ) (ψ r s u : ℝ) :=
  -(integral (π^2/wedge n) (π*ψ/wedge n) (wedge n/π) u) /
    (4*π^2*(wedge n/π) * √(2*r*s))

theorem coefficient_zero {n : ℕ} (hn : 5 ≤ n) {ψ : ℝ}
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    coefficient n ψ r s 0 = cone n ψ / (2*√(r*s)) := by
  have hw := wedge_pos hn
  have hd := sub_ne_zero.mpr h
  rw [coefficient,at_front _ h,cone,mul_assoc (2:ℝ) r s,sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  field_simp
  rw [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  ring

theorem jump {n : ℕ} (hn : 5 ≤ n) {ψ : ℝ}
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (coefficient n ψ r s) (𝓝[>] 0) (𝓝 (cone n ψ / (2*√(r*s)))) := by
  rw [← coefficient_zero hn h hr hs]
  exact ((integral_continuous _ h).neg.div_const _).continuousWithinAt

end Polygon.Hexagon.Packet.Front
