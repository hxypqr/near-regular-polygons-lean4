import Polygon.OrbitWordParamConeAverage

/-! # Joint analytic control of the moving wedge opening and angular argument -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

open FormalMultilinearSeries
open scoped NNReal ENNReal

/-- Analytic dependence on the square of the real hyperbolic argument. -/
private theorem entire_cosh :
    ∃ J : ℝ → ℝ, AnalyticAt ℝ J 0 ∧ ∀ x, J (x^2) = cosh x := by
  let c := fun n : ℕ => (Nat.factorial (2*n) : ℝ)⁻¹
  let P := FormalMultilinearSeries.ofScalars ℝ c
  have hr : (1:ℝ≥0∞) ≤ P.radius := by
    have hs : Summable fun n => ‖P n‖ * ((1:ℝ≥0):ℝ) ^ n := by
      simp only [P,ofScalars_norm,c,NNReal.coe_one,one_pow,mul_one]
      simpa only [one_pow,one_div] using (Real.hasSum_cosh 1).summable.norm
    simpa using P.le_radius_of_summable hs
  refine ⟨P.sum,(P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticAt,fun x => ?_⟩
  change FormalMultilinearSeries.ofScalarsSum c _ = _
  rw [ofScalars_sum_eq,Real.cosh_eq_tsum]
  exact tsum_congr fun i => by rw [smul_eq_mul,← pow_mul,div_eq_inv_mul]

abbrev Angle := ℝ × ℝ

def A (u : Angle) := π^2 / u.1
def B (u : Angle) := π*u.2 / u.1
def κ (u : Angle) := u.1/π
def kernel (u : Angle) (v : ℝ) :=
  -(2:ℝ) * angularFactor (A u) (B u) (κ u) v / (4*π^2*κ u*√2)
def leading (u : Angle) :=
  sin (A u) / (2*u.1 * (cos (A u) - cos (B u)))

structure Legal (u : Angle) : Prop where
  positive : 0 < u.1
  strict : cos (A u) ≠ cos (B u)

variable {u : Angle}

theorem Legal.value (h : Legal u) : π * kernel u 0 = leading u := by
  have hp := h.positive
  have he := sub_ne_zero.mpr h.strict
  rw [kernel,angularFactor,add_zero,arcosh_zero,zero_div,cosh_zero,Front.angular _ _ h.strict,
    leading,κ]
  rw [add_zero]
  field_simp
  linear_combination -4 * sin (A u) * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma Legal.smooth (h : Legal u) : ContDiffAt ℝ 1 leading u := by
  have hp := h.positive
  have hd := sub_ne_zero.mpr h.strict
  have ha : ContDiffAt ℝ 1 A u := contDiffAt_const.div contDiffAt_fst hp.ne'
  have hb : ContDiffAt ℝ 1 B u := (contDiffAt_const.mul contDiffAt_snd).div contDiffAt_fst hp.ne'
  exact ha.sin.div ((contDiffAt_const.mul contDiffAt_fst).mul (ha.cos.sub hb.cos))
    (mul_ne_zero (by positivity) hd)

theorem Legal.extension (h : Legal u) :
    ∃ F : Angle × ℝ → ℝ, AnalyticAt ℝ F (u,0) ∧
      ∀ᶠ z in 𝓝 (u,(0:ℝ)), 0 ≤ z.2 → F z = kernel z.1 z.2 := by
  obtain ⟨J,hJ,he⟩ := entire_cosh
  obtain ⟨S,hS,hE⟩ := square_extension
  have hs : S 0 = 0 := by simpa using hE.self_of_nhds le_rfl
  let p : Angle × ℝ := (u,0)
  have hx : AnalyticAt ℝ (fun z : Angle × ℝ => z.1.1) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp
      (f:=Prod.fst) ((ContinuousLinearMap.fst ℝ Angle ℝ).analyticAt p)
  have hy : AnalyticAt ℝ (fun z : Angle × ℝ => z.1.2) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp
      (f:=Prod.fst) ((ContinuousLinearMap.fst ℝ Angle ℝ).analyticAt p)
  have hz : AnalyticAt ℝ (@Prod.snd Angle ℝ) p :=
    (ContinuousLinearMap.snd ℝ Angle ℝ).analyticAt p
  have hp := h.positive
  have hk : 0 < κ u := div_pos hp pi_pos
  have ha : AnalyticAt ℝ (fun z : Angle × ℝ => A z.1) p := analyticAt_const.div hx hp.ne'
  have hb : AnalyticAt ℝ (fun z : Angle × ℝ => B z.1) p := (analyticAt_const.mul hy).div hx hp.ne'
  have hc : AnalyticAt ℝ (fun z : Angle × ℝ => κ z.1) p := hx.div_const
  let t := fun z : Angle × ℝ => J (S z.2 / κ z.1^2)
  have ht : AnalyticAt ℝ t p := by
    have ha' : AnalyticAt ℝ J (S p.2 / κ p.1^2) := by
      simp only [p,hs,zero_div]
      exact hJ
    exact ha'.comp (f:=fun z : Angle × ℝ => S z.2 / κ z.1^2)
      ((hS.comp (f:=@Prod.snd Angle ℝ) (x:=p) hz).div (hc.pow 2) (pow_ne_zero _ hk.ne'))
  have ht0 : t p = 1 := by
    have hj : J 0 = 1 := by simpa using he 0
    simp [p,t,hs,hj]
  have hd : (t p - cos (A p.1 + B p.1)) * (t p - cos (A p.1 - B p.1)) ≠ 0 := by
    rw [ht0,Front.denominator]
    exact pow_ne_zero _ (sub_ne_zero.mpr h.strict)
  let G := fun z : Angle × ℝ =>
    (sin (A z.1+B z.1)/(t z-cos (A z.1+B z.1)) +
     sin (A z.1-B z.1)/(t z-cos (A z.1-B z.1))) / √(2+z.2)
  have hg : AnalyticAt ℝ G p := by
    have hr : AnalyticAt ℝ (fun z : Angle × ℝ => √(2+z.2)) p :=
      (Front.analytic_sqrt (by norm_num [p] : 0 < 2+p.2)).comp
        (f:=fun z : Angle × ℝ => 2+z.2) (analyticAt_const.add hz)
    exact (((Real.analyticAt_sin.comp (ha.add hb)).div
      (ht.sub (Real.analyticAt_cos.comp (ha.add hb))) (left_ne_zero_of_mul hd)).add
      ((Real.analyticAt_sin.comp (ha.sub hb)).div
        (ht.sub (Real.analyticAt_cos.comp (ha.sub hb))) (right_ne_zero_of_mul hd))).div hr
          (by norm_num [p])
  refine ⟨fun z => -2 * G z / (4*π^2*κ z.1*√2),
    (analyticAt_const.mul hg).div ((analyticAt_const.mul hc).mul analyticAt_const) ?_,?_⟩
  · change 4*π^2*κ u*√2 ≠ 0
    positivity
  filter_upwards [hz.continuousAt.eventually hE] with z he' hq
  have hh : t z = cosh (arcosh (1+z.2)/κ z.1) := by
    unfold t
    rw [he' hq,←div_pow,he]
  simp only [G,hh,kernel,angularFactor]

end Cone

end Polygon.Transfer.NormalForm
