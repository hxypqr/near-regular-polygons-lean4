import Polygon.StrictSpace

/-! An integrated translation estimate on smooth trials. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal

variable {K : Body} {u : Plane → ℝ}

lemma segment_formula (hu : Trials.Smooth u) (x h : Plane) :
    (∫ t in Icc (0:ℝ) 1, fderiv ℝ u (x+t • h) h) = u (x+h)-u x := by
  let F := fun t : ℝ => x+t • h
  have hc : Continuous (fun t : ℝ => fderiv ℝ u (F t) h) := by
    have hf : Continuous F := by unfold F; fun_prop
    exact ((hu.cd.continuous_fderiv (by simp)).comp hf).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt F h t := by
    simpa [F] using ((hasDerivAt_id' t).smul_const h).const_add x
  have hdf (t : ℝ) : HasDerivAt (fun t => u (F t)) (fderiv ℝ u (F t) h) t :=
    (hu.cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hdf t) (hc.intervalIntegrable (μ:=volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hh
  simpa [F] using hh

lemma compact_swap {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β] [T2Space α] [T2Space β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [SFinite μ] [SFinite ν] {A : Set α} {B : Set β}
    (hA : IsCompact A) (hB : IsCompact B) {F : α → β → ℝ}
    (hc : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) ((μ.restrict A).prod (ν.restrict B)) := by
  rw [Measure.prod_restrict]
  exact hc.continuousOn.integrableOn_compact (hA.prod hB)

lemma mass_on (hs : tsupport u ⊆ interior K.pts) :
    (∫ x in K.pts, u x ^ 2) = Trials.mass u := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [(Trials.away (u:=u) (fun h => hx (interior_subset (hs h)))).1]
  norm_num

lemma weighted_correlation {p q : ℝ} (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    {h : Plane} {r : ℝ} (hpq : p*q = r) (hh : ‖h‖ ≤ r) :
    2 * (Trials.mass u - ∫ x in K.pts, u x * u (x+h)) ≤
      (p^2 * Trials.mass u + q^2 * Trials.energy u) := by
  let D := fun x (t : ℝ) => -2*u x * (fderiv ℝ u (x+t • h) h)
  have hc : Continuous (Function.uncurry D) := by
    have hd : Continuous (fun p : Plane × ℝ => fderiv ℝ u (p.1 + p.2 • h) h) :=
      ((hu.cd.continuous_fderiv (by simp)).comp
        (show Continuous (fun p : Plane × ℝ => p.1 + p.2 • h) by fun_prop)).clm_apply continuous_const
    exact (continuous_const.mul (hu.cd.continuous.comp continuous_fst)).mul hd
  have hi := compact_swap (μ:=volume) (ν:=volume) K.compact
    (isCompact_Icc (a:=0) (b:=1)) hc
  have hx : IntegrableOn (fun x => u x * u (x+h)) K.pts :=
    (hu.cd.continuous.mul (hu.cd.continuous.comp
      (continuous_id.add continuous_const))).continuousOn.integrableOn_compact K.compact
  have he (x) : (∫ t in Icc (0:ℝ) 1, D x t) = 2 * (u x^2 - u x * u (x+h)) := by
    unfold D
    rw [integral_const_mul,segment_formula hu]
    ring
  have hbound (t : ℝ) :
      (∫ x in K.pts, D x t) ≤ (p^2 * Trials.mass u + q^2 * Trials.energy u) := by
    let F := fun x => p^2*u x^2 + q^2*‖fderiv ℝ u (x+t • h)‖^2
    have hF : Integrable F := (hu.mass_int.const_mul _).add ((hu.energy_int.comp_add_right (t • h)).const_mul _)
    have hd : IntegrableOn (fun x => D x t) K.pts :=
      (hc.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact K.compact
    calc
      _ ≤ ∫ x in K.pts, F x := by
        apply integral_mono hd hF.integrableOn
        intro x
        have hd' := (fderiv ℝ u (x+t • h)).le_opNorm h
        rw [Real.norm_eq_abs] at hd'
        have ha := hd'.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
        change D x t ≤ F x
        unfold D F
        refine (le_abs_self _).trans ?_
        rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
        refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
        rw [← hpq]
        have hsq := sq_nonneg (p*|u x| - q*‖fderiv ℝ u (x+t • h)‖)
        rw [sub_sq,mul_pow,mul_pow,sq_abs] at hsq
        linarith only [hsq]
      _ ≤ ∫ x, F x := setIntegral_le_integral hF
        (Filter.Eventually.of_forall fun x => add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = _ := by
        unfold F
        rw [integral_add (hu.mass_int.const_mul _) ((hu.energy_int.comp_add_right (t • h)).const_mul _),
          integral_const_mul,integral_const_mul,
          integral_add_right_eq_self (fun y => ‖fderiv ℝ u y‖^2)]
        rfl
  have hlt := integral_mono hi.integral_prod_right
    (integrableOn_const (μ:=volume) (s:=Icc (0:ℝ) 1) isCompact_Icc.measure_ne_top
      (C:=(p^2 * Trials.mass u + q^2 * Trials.energy u))) hbound
  change (∫ t in Icc (0:ℝ) 1, ∫ x in K.pts, D x t) ≤
    (∫ _ in Icc (0:ℝ) 1, (p^2 * Trials.mass u + q^2 * Trials.energy u)) at hlt
  rw [← integral_integral_swap hi] at hlt
  simp_rw [he] at hlt
  rw [integral_const_mul,integral_sub hu.mass_int.integrableOn hx,mass_on hs] at hlt
  simpa [setIntegral_const,Real.volume_real_Icc] using hlt

lemma correlation_bound (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    {h : Plane} {r : ℝ} (hr : 0 < r) (hh : ‖h‖ ≤ r) :
    2 * (Trials.mass u - ∫ x in K.pts, u x * u (x+h)) ≤
      r * (Trials.mass u + Trials.energy u) := by
  simpa only [Real.sq_sqrt hr.le,mul_add] using
    weighted_correlation hu hs (Real.mul_self_sqrt hr.le) hh

end Polygon.Strict
