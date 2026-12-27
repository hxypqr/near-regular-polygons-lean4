import Polygon.BridgeAngularDensity
import Polygon.OrbitSectorRadialRecursion

/-! # A first step followed by a spherical average of the remaining observations -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

open CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma shell_any {x : Space} {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hx : ‖x‖ = a) :
    a*b * (∫ u : Unit, Radial.g h (x - b • u.val) ∂surface) =
      Scalar.g h (a-b) - Scalar.g h (a+b) := by
  have he : ‖a • axis‖ = ‖x‖ := by
    rw [hx,norm_smul,axis_norm,Real.norm_of_nonneg ha.le,mul_one]
  let Q := (ℝ ∙ (a • axis - x))ᗮ.reflection
  have hQ : Q (a • axis) = x := Submodule.reflection_sub he
  let f (u : Unit) := Radial.g h (x - b • u.val)
  have hm : Measurable f := by unfold f Radial.g; fun_prop
  have hi := integral_map (act_preserving Q).measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := surface.map (act Q)))
  rw [(act_preserving Q).map_eq] at hi
  refine Eq.trans (congrArg (fun z => a*b*z) hi) ?_
  rw [← shell ha hb hh]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  change Radial.g h (x - b • Q u.val) = _
  rw [← hQ,← map_smul Q,← map_sub Q,Radial.g,Q.norm_map]
  rfl

def average (h : ℝ) (x : Space) (b : ℝ) (I : Finset Time) (S : Time → Set ℝ) : ℝ :=
  ∫ u : Unit, Radial.g h (x - b • u.val) *
    Radial.loops.real (Radial.events h x (b • u.val) I S) ∂surface

def pairStep (c : Scalar.Cut) (h : ℝ) (x : Space) (b : ℝ) (I : Finset Time)
    (S : Time → Set ℝ) (p : Unit × Space) :=
  Radial.g (h*c.a) (x-p.2) * (Radial.g (h*c.b) (p.2-b • p.1.val) *
    Radial.loops.real (Radial.events (h*c.b) p.2 (b • p.1.val) I (S ∘ c.after)))

private lemma bounded_prod {ν : Measure Space} [SFinite ν] {f : Space → ℝ} {g H : Unit × Space → ℝ}
    (hf : Integrable f ν) (hg : Measurable g) (hH : Measurable H)
    {C : ℝ} (h₁ : ∀ p, 0 ≤ g p) (h₂ : ∀ p, g p ≤ C)
    (h₃ : ∀ p, 0 ≤ H p) (h₄ : ∀ p, H p ≤ 1) :
    Integrable (fun p => f p.2 * (g p * H p)) (surface.prod ν) := by
  refine (hf.comp_snd surface).mul_bdd (c := C)
    (g := fun p => g p * H p) (hg.mul hH).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h₁ _) (h₃ _))]
  exact (mul_le_of_le_one_right (h₁ _) (h₄ _)).trans (h₂ _)

lemma left_integrable {h : ℝ} (hh : 0 < h) (x : Space) (ν : Measure Space) (hv : ν ≤ volume) :
    Integrable (fun w => Radial.g h (x-w)) ν :=
  ((Radial.integrable_g hh).comp_sub_left x).mono_measure hv

lemma right_meas (h b : ℝ) (I : Finset Time) {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    Measurable (fun p : Unit × Space =>
      Radial.loops.real (Radial.events h p.2 (b • p.1.val) I S)) := by
  have hc : Continuous (fun p : Unit × Space => (p.2,b • p.1.val)) :=
    continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).const_smul b)
  have hv := (Radial.events_meas h I hm).comp hc.measurable
  simp only [Function.comp_def] at hv
  exact hv

lemma normal_meas (h b : ℝ) :
    Measurable (fun p : Unit × Space => Radial.g h (p.2-b • p.1.val)) := by
  have hc : Continuous (fun z => Radial.g h z) := by unfold Radial.g; fun_prop
  exact (hc.comp (continuous_snd.sub
    ((continuous_subtype_val.comp continuous_fst).const_smul b))).measurable

lemma pair_integrable (c : Scalar.Cut) {h : ℝ} (hh : 0 < h) (x : Space) (b : ℝ)
    (I : Finset Time) {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) (ν : Measure Space)
    [SFinite ν] (hv : ν ≤ volume) : Integrable (pairStep c h x b I S) (surface.prod ν) := by
  have hi := bounded_prod
    (left_integrable (mul_pos hh c.ha) x ν hv)
    (normal_meas (h*c.b) b)
    (right_meas (h*c.b) b I (S := S ∘ c.after) (fun t => hm (c.after t)))
    (fun p => Radial.g_nonneg _ _) (fun p => Radial.g_bound (mul_pos hh c.hb) _)
    (fun p => measureReal_nonneg) (fun p => measureReal_le_one)
  exact hi

end Polygon.Hinge.Tent.FourBridge.Spherical
