import Polygon.OrbitSectorFactor
import Polygon.OrbitSectorEvents

/-! # Gaussian change of variables and integrable scalar densities -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma g_eq_pdf {h : ℝ} (hh : 0 < h) : g h = gaussianPDFReal 0 h.toNNReal := by
  funext x
  simp only [g,gaussianPDFReal_def,Real.coe_toNNReal h hh.le,sub_zero]

lemma integrable_g {h : ℝ} (hh : 0 < h) : Integrable (g h) := by
  rw [g_eq_pdf hh]
  exact integrable_gaussianPDFReal _ _

lemma normal_integral (f : ℝ → ℝ) :
    (∫ z, f z ∂gaussianReal 0 1) = ∫ z, g 1 z * f z := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top),g_eq_pdf one_pos,Real.toNNReal_one]
  simp only [toReal_gaussianPDF,smul_eq_mul]

lemma events_meas_left (h b : ℝ) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    Measurable (fun v => loops.real (events h v b I S)) := by
  have H : MeasurableSet {p : ℝ × RPath | p.2 ∈ events h p.1 b I S} :=
    meas_events h I hm measurable_fst measurable_const measurable_snd
  exact (measurable_measure_prodMk_left H).ennreal_toReal

lemma events_integrable {h : ℝ} (hh : 0 < h) (b : ℝ) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    Integrable (fun v => g h (v-b) * loops.real (events h v b I S)) := by
  refine ((integrable_g hh).comp_sub_right b).mul_bdd (c:=1)
    (events_meas_left h b I hm).aestronglyMeasurable (ae_of_all _ fun _ => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

variable (c : Cut) {h a b : ℝ}

lemma mid_integral (hh : 0 < h) (a b : ℝ) (f : ℝ → ℝ) :
    (∫ v, f v) = ∫ z, sqrt (h*c.a*c.b) * f (mid c h a b z) := by
  have hp := sqrt_pos_of_pos (mul_pos (mul_pos hh c.ha) c.hb)
  rw [integral_const_mul]
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x => f (c.b*a+c.a*b-x)) _ (hR:=hp.le)
  simp only [smul_eq_mul,Module.finrank_self,pow_one,integral_sub_left_eq_self] at he
  unfold mid
  rw [he, mul_inv_cancel_left₀ hp.ne']

theorem recurse_integrable (hh : 0 < h) (_ha : 0 < a) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    IntegrableOn (fun v => (g (h*c.a) (a-v) - g (h*c.a) (a+v)) *
      (g (h*c.b) (v-b) * loops.real (events (h*c.b) v b I (S ∘ c.after)))) (Ioi 0 ∩ S c.point) := by
  apply Integrable.integrableOn
  have hm' := events_integrable (mul_pos hh c.hb) b I (S:=S ∘ c.after) (fun _ => hm _)
  refine hm'.bdd_mul (c:=(sqrt (2*π*(h*c.a)))⁻¹) (by unfold g; fun_prop)
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [g_bound (mul_pos hh c.ha) (a-v),g_bound (mul_pos hh c.ha) (a+v),
    g_nonneg (h*c.a) (a-v),g_nonneg (h*c.a) (a+v)]

end Hinge.Tent.FourBridge.Scalar
end Polygon
