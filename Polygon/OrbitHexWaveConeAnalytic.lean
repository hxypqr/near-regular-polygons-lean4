import Polygon.OrbitHexWaveConeFront

/-! The square of the inverse hyperbolic cosine is nonsingular at the
tip. Inverting the even Taylor series first gives an analytic extension
of the angular factor across the front, for every cone angle. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal

private def coeff (n : ℕ) : ℝ := (Nat.factorial (2*n) : ℝ)⁻¹
private def evenSeries := FormalMultilinearSeries.ofScalars ℝ coeff
private def evenCosh : ℝ → ℝ := evenSeries.sum

private lemma evenCosh_sq (x : ℝ) : evenCosh (x^2) = cosh x := by
  change FormalMultilinearSeries.ofScalarsSum coeff _ = _
  rw [ofScalars_sum_eq,Real.cosh_eq_tsum]
  apply tsum_congr
  intro n
  rw [coeff,smul_eq_mul,← pow_mul,div_eq_inv_mul]

private lemma evenCosh_zero : evenCosh 0 = 1 := by simpa using evenCosh_sq 0

private lemma evenCosh_power : HasFPowerSeriesAt evenCosh evenSeries 0 := by
  have h : (1:ℝ≥0∞) ≤ evenSeries.radius := by
    have hs : Summable fun n => ‖evenSeries n‖ * ((1:ℝ≥0):ℝ) ^ n := by
      simp only [evenSeries,ofScalars_norm,coeff,NNReal.coe_one,one_pow,mul_one]
      simpa only [one_pow,one_div] using (Real.hasSum_cosh 1).summable.norm
    simpa using evenSeries.le_radius_of_summable hs
  exact ⟨_,evenSeries.hasFPowerSeriesOnBall (zero_lt_one.trans_le h)⟩

theorem square_extension :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ᶠ q in 𝓝 (0:ℝ), 0 ≤ q → F q = arcosh (1+q)^2 := by
  have ha := evenCosh_power.analyticAt
  have hd : deriv evenCosh 0 ≠ 0 := by
    rw [evenCosh_power.hasDerivAt.deriv,evenSeries,ofScalars_apply_eq]
    norm_num [coeff,Nat.factorial]
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℝ g (evenCosh 0) := ha.analyticAt_localInverse hd
  have ht : ContinuousAt (fun q : ℝ => arcosh (1+q)) 0 := by
    unfold arcosh
    exact ContinuousAt.log (by fun_prop) (by simp)
  have hu : Tendsto (fun q : ℝ => arcosh (1+q)^2) (𝓝 0) (𝓝 0) := by
    simpa [Pi.pow_def] using (ht.pow 2).tendsto
  refine ⟨fun q => g (1+q),?_,?_⟩
  · rw [evenCosh_zero] at hg
    exact (show AnalyticAt ℝ g (1+(0:ℝ)) by simpa using hg).comp
      (show AnalyticAt ℝ (fun q : ℝ => 1+q) 0 from analyticAt_const.add analyticAt_id)
  · filter_upwards [hu.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)] with q h hq
    rw [evenCosh_sq,Real.cosh_arcosh (by linarith : 1 ≤ 1+q)] at h
    exact h

theorem hyperbolic_extension (κ : ℝ) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧
      ∀ᶠ q in 𝓝 (0:ℝ), 0 ≤ q → H q = cosh (arcosh (1+q)/κ) := by
  obtain ⟨F,hf,he⟩ := square_extension
  have hz : F 0 = 0 := by simpa using he.self_of_nhds le_rfl
  refine ⟨fun q => evenCosh (F q / κ^2),?_,?_⟩
  · have hc : AnalyticAt ℝ evenCosh (F 0 / κ^2) := by
      rw [hz,zero_div]
      exact evenCosh_power.analyticAt
    exact hc.comp (f:=fun q => F q / κ^2) (hf.div_const (c:=κ^2))
  · filter_upwards [he] with q h hq
    rw [h hq,← div_pow,evenCosh_sq]


lemma analytic_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let f := fun t : ℝ => t^2
  have ha : AnalyticAt ℝ f (√x) := analyticAt_id.pow 2
  have hd : deriv f (√x) ≠ 0 := by
    simp [f,Real.sqrt_ne_zero'.mpr hx]
  have hg := ha.analyticAt_localInverse hd
  have hx' : f (√x) = x := sq_sqrt hx.le
  rw [hx'] at hg
  apply hg.congr
  filter_upwards [Real.continuous_sqrt.continuousAt.eventually
    (ha.hasStrictDerivAt.eventually_left_inverse hd),eventually_gt_nhds hx] with z hz hp
  rw [show f (√z) = z from sq_sqrt hp.le] at hz
  exact hz

theorem angular_extension {A B : ℝ} (κ : ℝ) (h : cos A ≠ cos B) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ᶠ q in 𝓝 (0:ℝ), 0 ≤ q → F q = angularFactor A B κ q := by
  obtain ⟨H,hH,he⟩ := hyperbolic_extension κ
  have hz : H 0 = 1 := by simpa using he.self_of_nhds le_rfl
  have hd : (H 0 - cos (A+B))*(H 0 - cos (A-B)) ≠ 0 := by
    rw [hz,denominator]
    exact pow_ne_zero _ (sub_ne_zero.mpr h)
  refine ⟨fun q => (sin (A+B)/(H q-cos (A+B)) + sin (A-B)/(H q-cos (A-B))) / √(2+q),
    ?_,?_⟩
  · have ha : AnalyticAt ℝ (fun q : ℝ => 2+q) 0 := analyticAt_const.add analyticAt_id
    have hs : AnalyticAt ℝ (fun q : ℝ => √(2+q)) 0 :=
      (analytic_sqrt (by norm_num : (0:ℝ) < 2+0)).comp (f:=fun q : ℝ => 2+q) ha
    exact ((analyticAt_const.div (hH.sub analyticAt_const) (left_ne_zero_of_mul hd)).add
      (analyticAt_const.div (hH.sub analyticAt_const) (right_ne_zero_of_mul hd))).div hs
      (by norm_num)
  · filter_upwards [he] with q hq hq'
    rw [hq hq']
    rfl

end Polygon.Hexagon.Packet.Front
