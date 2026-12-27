import Polygon.BridgeFourResidual
import Polygon.BridgeFourPeak
import Polygon.BridgeJoint

/-! # The excursion data on a concrete probability space

The auxiliary uniform coordinate is reserved for sampling the relative
angle of the initial and final vectors of a radial bridge. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Filter Topology Metric Real CornerRate Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

def uniform : Measure ℝ := volume.restrict (Icc 0 1)
instance uniform_prob : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform,Real.volume_Icc]⟩

abbrev Ω := Sample × ℝ
def measure := law.prod uniform
instance measure_prob : IsProbabilityMeasure measure := by unfold measure; infer_instance

lemma pinned (p : Sample) (t : Time) (ht : weight t ≤ 0) : b p t = 0 ∧ Z p t = 0 := by
  have h : t = start ∨ t = finish := by
    by_cases h : 0 < t.val ∧ t.val < 1
    · change 2 * min t.val (1-t.val) ≤ 0 at ht
      exact False.elim (ht.not_gt (mul_pos two_pos (lt_min h.1 (sub_pos.mpr h.2))))
    rcases t.property.1.eq_or_lt with e|e
    · exact Or.inl (Subtype.ext e.symm)
    exact Or.inr (Subtype.ext (le_antisymm t.property.2 (not_lt.mp fun h' => h ⟨e,h'⟩)))
  have hz : position (paths p) t = 0 := by
    rcases h with rfl|rfl <;> simp [position,Cameron.loop_start,Cameron.loop_finish]
  change horizontal (position (paths p) t) = 0 ∧ transverse (position (paths p) t) = 0
  rw [hz,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

lemma forget : MeasurePreserving Prod.fst measure law := measurePreserving_fst

lemma independent_product (a : ℝ) :
    IndepFun (fun p : Ω => residual a (b p.1) (Z p.1)) (fun p => midValue (b p.1)) measure := by
  let F := fun p => residual a (b p) (Z p)
  let G := fun p => midValue (b p)
  have hf : Measurable F := (rem_continuous a).measurable
  have hg : Measurable G := ((continuous_eval_const middle).comp b_continuous).neg.measurable
  change IndepFun (F ∘ Prod.fst) (G ∘ Prod.fst) measure
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    (hg.comp measurable_fst).aemeasurable).mpr
  change measure.map ((fun p => (F p,G p)) ∘ Prod.fst) = _
  rw [← Measure.map_map (hf.prodMk hg) measurable_fst,← Measure.map_map hf measurable_fst,
    ← Measure.map_map hg measurable_fst,forget.map_eq]
  exact (independent a).map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

def excursion (a : ℝ) : Excursion measure a Space where
  b p := b p.1
  Z p := Z p.1
  pinned p := pinned p.1
  measurable := b_continuous.measurable.comp measurable_fst
  remMeas := (rem_continuous a).measurable.comp measurable_fst
  independent := independent_product a
  small d hd := by
    have hm : MeasurableSet {p | ‖residual a (b p) (Z p)‖ < d} :=
      (isOpen_lt (rem_continuous a).norm continuous_const).measurableSet
    exact (small a d hd).trans_eq (forget.measureReal_preimage hm.nullMeasurableSet).symm
  midpoint l u h := by
    have hg : Measurable (fun p => midValue (b p)) :=
      ((continuous_eval_const middle).comp b_continuous).neg.measurable
    exact (forget.measureReal_preimage (hg measurableSet_Ioc).nullMeasurableSet).trans (midpoint l u h)
  upper := by
    intro F hF c d hc hd h
    filter_upwards [upper F hF c d hc hd h] with t ht
    have hm : MeasurableSet {p | (√(2*t) • b p,√(2*t) • Z p) ∈ F} :=
      (hF.preimage ((b_continuous.const_smul (√(2*t))).prodMk
        (Z_continuous.const_smul (√(2*t))))).measurableSet
    exact (forget.measureReal_preimage hm.nullMeasurableSet).trans_le ht

end Polygon.Hinge.Tent.FourBridge
