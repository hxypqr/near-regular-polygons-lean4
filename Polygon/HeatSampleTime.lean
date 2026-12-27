import Polygon.TailArcHeat

/-! # Positive-time analyticity of the marked heat row

The two ray integrals continue holomorphically into intersecting half-planes.
At height zero the resolvent series is independent of time, so its fixed
diagonal coefficients can be evaluated by those same integrals. The
projection of the resulting Taylor jet is a finite linear combination. -/

noncomputable section
namespace Polygon
open Filter Topology

namespace Tail.ArcHeat
open Real MeasureTheory Set

variable {t : ℝ} {v : ℂ}

private def integrand (v : ℂ) (P : Profile) (z : ℂ) (s : ℝ) :=
  Complex.exp (-(z*v) * s) * P s

private def diffIntegrand (v : ℂ) (P : Profile) (z : ℂ) (s : ℝ) :=
  Complex.exp (-(z*v) * s) * (-v * s) * P s

private lemma holomorphic (v : ℂ) (P : Profile) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ s in Ioi (0:ℝ), integrand v P z s)
      {z | 0 < (z*v).re} := by
  intro z hz
  change 0 < (z*v).re at hz
  let a := (z*v).re/2
  have ha : 0 < a := half_pos hz
  let S : Set ℂ := {w | a < (w*v).re}
  have hs : S ∈ 𝓝 z := (show Continuous (fun w : ℂ => (w*v).re) by fun_prop).continuousAt
    (lt_mem_nhds (half_lt_self hz))
  have hc (w : ℂ) : Continuous (integrand v P w) :=
    Continuous.mul (by fun_prop) P.continuous
  have hd : Continuous (diffIntegrand v P z) :=
    Continuous.mul (by fun_prop) P.continuous
  have hi : IntegrableOn (integrand v P z) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).integrable.mul_const ‖P‖).mono'
      (hc z).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [integrand,norm_mul,Complex.norm_exp,Complex.re_mul_ofReal,Complex.neg_re]
    exact mul_le_mul_of_nonneg_left (P.norm_coe_le_norm s) (exp_pos _).le
  have hb : IntegrableOn (fun s : ℝ => s * exp (-a*s) * (‖v‖*‖P‖)) (Ioi 0) := by
    simpa only [IntegrableOn,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1)
        (by norm_num) le_rfl ha).integrable.mul_const (‖v‖*‖P‖)
  have hbound : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ w ∈ S,
      ‖diffIntegrand v P w s‖ ≤ s * exp (-a*s) * (‖v‖*‖P‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hpos w hw
    change 0 < s at hpos
    change a < (w*v).re at hw
    rw [diffIntegrand,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg hpos.le,Complex.norm_exp,Complex.re_mul_ofReal,Complex.neg_re]
    have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) hpos.le)
    exact le_trans (mul_le_mul
      (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ‖v‖*s)) (P.norm_coe_le_norm s)
        (norm_nonneg _) (by positivity)) (le_of_eq (by ring))
  have hderiv (s : ℝ) (w : ℂ) :
      HasDerivAt (fun x => integrand v P x s) (diffIntegrand v P w s) w := by
    simpa only [integrand,diffIntegrand,Pi.neg_apply,one_mul] using! ((((hasDerivAt_id' w).mul_const v).neg.mul_const
      (s:ℂ)).cexp.mul_const (P s))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=integrand v P) (F':=diffIntegrand v P) hs
    (Eventually.of_forall fun w => (hc w).aestronglyMeasurable) hi hd.aestronglyMeasurable
    hbound hb (ae_of_all _ fun s w _ => hderiv s w)).2.differentiableAt.differentiableWithinAt

def profileTime (v : ℂ) (P : Profile) (t : ℝ) :=
  ∫ s in Ioi (0:ℝ), integrand v P t s

theorem profile_analytic (hv : v.re = 1) (P : Profile) (ht : 0 < t) :
    AnalyticAt ℝ (profileTime v P) t := by
  have ha : {z : ℂ | 0 < (z*v).re} ∈ 𝓝 (t:ℂ) := by
    have h : 0 < ((t:ℂ)*v).re := by rw [Complex.re_ofReal_mul,hv,mul_one];exact ht
    exact (show Continuous (fun w : ℂ => (w*v).re) by fun_prop).continuousAt (lt_mem_nhds h)
  exact ((holomorphic v P).analyticAt ha).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)

theorem profile_eq (hv : v.re = 1) (P : Profile) (ht : 0 < t) :
    profileTime v P t = laplace ht hv P := by
  change (∫ s in Ioi (0:ℝ), integrand v P t s) = ∫ s in Ioi (0:ℝ), weight t v s * P s
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [integrand,weight,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf

def response (P : Rays) (t : ℝ) : ℝ :=
  (2*Complex.I * (lo * profileTime lo P.1 t - hi * profileTime hi P.2 t)).re

theorem response_eq (P : Rays) (ht : 0 < t) : response P t = normalized ht P := by
  rw [response,profile_eq lo_re _ ht,profile_eq hi_re _ ht]
  change _ = (transform ht 0 P).re
  simp only [transform,neg_zero,zero_mul,exp_zero,Complex.ofReal_one,one_smul]
  rfl

theorem response_analytic (P : Rays) (ht : 0 < t) : AnalyticAt ℝ (response P) t := by
  apply (Complex.reCLM.analyticAt _).comp (f:=fun u : ℝ =>
    2*Complex.I * (lo * profileTime lo P.1 u - hi * profileTime hi P.2 u))
  exact analyticAt_const.mul ((analyticAt_const.mul (profile_analytic lo_re P.1 ht)).sub
    (analyticAt_const.mul (profile_analytic hi_re P.2 ht)))

end Tail.ArcHeat

namespace OrbitFactor
open OrbitMark Tail Tail.ArcHeat
variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι]

theorem time_diagonal (hn : 3 ≤ n) (hR : Regular n R) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (x : space n) :
    AnalyticAt ℝ (fun u => (marked_estimates hn hR).marked.fullSeries u k (fun _ => x)) t := by
  obtain ⟨P,r,hP⟩ := marked_resolvent hn hR
  apply (response_analytic (P k (fun _ => x)) ht).congr
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [response_eq _ hu]
  exact diag_unique ((normalized hu).comp_hasFPowerSeriesOnBall hP).hasFPowerSeriesAt
    ((marked_estimates hn hR).expansion u hu)
    (Eventually.of_forall fun y => normalized_eq hu (body hn hR y)) k x

theorem time_analytic (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun u => (marked_estimates hn hR).marked.fullRow A u) t := by
  obtain ⟨D,_,hd⟩ := (marked_estimates hn hR).marked.finite_directions A
  simp only [hd,Directions.row]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (time_diagonal hn hR ht (D.order i) (D.dir i)).smul analyticAt_const

end OrbitFactor
end Polygon

