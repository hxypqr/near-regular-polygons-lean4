import Polygon.CornerRateKernelSandwich
import Polygon.CornerRateKernelFrontier

/-! # Almost-everywhere regularity of the killed Brownian kernel
The exceptional sets are tested separately on the diagonal and on
the full product space. A product-null assertion alone gives no
control over the diagonal. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real
open Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
variable {K : Body} {t : ℝ}

lemma regular_family {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (a : X → Plane × Plane) (ha : Measurable a) (ht : 0 < t)
    (h : ∀ p, ∀ᵐ z ∂μ, p ∈ closedSurvives K t (a z).1 (a z).2 →
      p ∈ survives K t (a z).1 (a z).2) :
    ∀ᵐ z ∂μ, ContinuousAt (Function.uncurry (killed K t)) (a z) := by
  haveI : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure
  have hm : MeasurableSet {q : X × Construction.Pair |
      q.2 ∈ closedSurvives K t (a q.1).1 (a q.1).2 →
        q.2 ∈ survives K t (a q.1).1 (a q.1).2} := by
    have hb : Measurable (fun q : X × Construction.Pair => (a q.1,q.2)) :=
      (ha.comp measurable_fst).prodMk measurable_snd
    simp only [imp_iff_not_or]
    exact ((closed_survives K t).measurableSet.preimage hb).compl.union
      ((open_survives K t).measurableSet.preimage hb)
  have hp : ∀ᵐ z ∂μ, ∀ᵐ p ∂standard, p ∈ closedSurvives K t (a z).1 (a z).2 →
      p ∈ survives K t (a z).1 (a z).2 :=
    (Measure.ae_ae_comm hm).mpr (ae_of_all _ h)
  filter_upwards [hp] with z hz
  exact regular K ht hz

lemma regular_diagonal (K : Body) (ht : 0 < t) :
    ∀ᵐ x ∂(volume : Measure Plane), ContinuousAt (fun y => killed K t x y) x := by
  have h : ∀ p, ∀ᵐ x ∂(volume : Measure Plane), p ∈ closedSurvives K t x x →
      p ∈ survives K t x x := by
    intro p
    have h' := translates_any K (fun u : Motion.Time => √(2*t) • pin (planar p) u)
    simpa only [survives,closedSurvives,mem_setOf_eq,sub_self,smul_zero,add_zero] using h'
  filter_upwards [regular_family (K:=K) (μ:=volume) (fun x : Plane => (x,x))
    (measurable_id.prodMk measurable_id) ht h] with x hx
  exact hx.comp (f:=fun y => (x,y)) (continuousAt_const.prodMk continuousAt_id)

lemma regular_product (K : Body) (ht : 0 < t) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ᵐ z ∂(volume : Measure Plane),
      ContinuousAt (fun y => killed K t y z) x := by
  have h : ∀ p, ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      p ∈ closedSurvives K t z.1 z.2 → p ∈ survives K t z.1 z.2 :=
    fun p => segments_any K (fun u : Motion.Time => u.val) (fun u => √(2*t) • pin (planar p) u)
  have hp := regular_family (K:=K) (μ:=volume) (id : Plane × Plane → _) measurable_id ht h
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
  filter_upwards [hx] with z hz
  exact hz.comp (f:=fun y => (y,z)) (continuousAt_id.prodMk continuousAt_const)

end Polygon.CornerRate.Kernel
