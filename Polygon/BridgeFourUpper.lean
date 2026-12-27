import Polygon.BridgeProductSplit
import Polygon.CornerRateBrownianConcrete

/-! # The closed-set bridge bound on the standard four-path space -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Filter Topology Set Real MeasureTheory ProbabilityTheory CornerRate CornerRate.Cameron
open Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

theorem closed_upper {μ : Measure BridgePath} [IsGaussian μ]
    (hm : (∫ x, id x ∂μ) = 0) (hk : Cameron.Kernel μ) :
    ClosedUpper (μ.prod μ) (path horizontal) (path transverse) := by
  intro F hF b d hb hbd h
  have hc := (path_continuous horizontal).prodMk (path_continuous transverse)
  have hu := double_upper hm hk (F := split ⁻¹' F) (hF.preimage hc) hb hbd (by
    intro p hp u v hu hv
    obtain ⟨f,g,hf,hg,he⟩ := split_lift hu hv
    exact (h _ hp f g hf hg).trans_eq he)
  simpa only [Set.mem_preimage,split,path_scale] using hu

abbrev Sample := Construction.Pair × Construction.Pair
def law : Measure Sample := standard.prod standard
instance law_gaussian : IsGaussian law := by
  haveI : IsGaussian standardReal := standardReal_spec.gaussian
  unfold law standard
  infer_instance

def paths (ω : Sample) : DoublePath := (planar ω.1,planar ω.2)
def b (ω : Sample) := path horizontal (paths ω)
def Z (ω : Sample) := path transverse (paths ω)

local instance : IsGaussian standard := by
  haveI := standardReal_spec.gaussian
  unfold standard
  infer_instance

lemma paths_law : MeasurePreserving paths law
    ((standard.map planar).prod (standard.map planar)) := by
  have hm : MeasurePreserving planar standard (standard.map planar) := ⟨planar.measurable,rfl⟩
  exact hm.prod hm

lemma upper : ClosedUpper law b Z := by
  haveI := standard_raw.gaussian.isGaussian_map
  have hu := closed_upper standard_raw.centeredLaw standard_raw.kernel
  intro F hF c d hc hd h
  filter_upwards [hu F hF c d hc hd h] with t ht
  let S := {p : DoublePath | (√(2*t) • path horizontal p,√(2*t) • path transverse p) ∈ F}
  have hs : MeasurableSet S := (hF.preimage
    (((path_continuous horizontal).const_smul (√(2*t))).prodMk
      ((path_continuous transverse).const_smul (√(2*t))))).measurableSet
  change law.real (paths ⁻¹' S) ≤ _
  rw [Measure.real,paths_law.measure_preimage hs.nullMeasurableSet]
  exact ht

end Polygon.Hinge.Tent.FourBridge
