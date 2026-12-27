import Polygon.CornerRateKernelSplitBridge

/-! Measurability and disintegration of a pair of survival events. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

def track (t : ℝ) (x y : Plane) (w : BridgePath) (u : T) : Plane :=
  x + u.val • (y-x) + √(2*t) • w u

def sectionSet (K : Body) (t : ℝ) (x y : Plane) : Set BridgePath :=
  {w | ∀ u, track t x y w u ∈ interior K.pts}

lemma open_section (K : Body) (t : ℝ) :
    IsOpen {z : (Plane × Plane) × BridgePath | z.2 ∈ sectionSet K t z.1.1 z.1.2} := by
  let S := {q : ((Plane × Plane) × BridgePath) × T |
    track t q.1.1.1 q.1.1.2 q.1.2 q.2 ∉ interior K.pts}
  have hc : Continuous (fun q : ((Plane × Plane) × BridgePath) × T =>
      track t q.1.1.1 q.1.1.2 q.1.2 q.2) := by unfold track; fun_prop
  have hS : IsClosed S := isOpen_interior.isClosed_compl.preimage hc
  have he : {z : (Plane × Plane) × BridgePath | z.2 ∈ sectionSet K t z.1.1 z.1.2}ᶜ =
      Prod.fst '' S := by
    ext z
    constructor
    · intro h
      simp only [mem_compl_iff, mem_setOf_eq, sectionSet, not_forall] at h
      obtain ⟨u, hu⟩ := h
      exact ⟨(z, u), hu, rfl⟩
    rintro ⟨⟨z, u⟩, hu, rfl⟩ h
    exact hu (h u)
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_fst_of_compactSpace _ hS

lemma section_meas (K : Body) (t : ℝ) (x y : Plane) :
    MeasurableSet (sectionSet K t x y) :=
  ((open_section K t).preimage (continuous_const.prodMk continuous_id :
    Continuous fun w : BridgePath => ((x,y),w))).measurableSet

lemma section_real (K : Body) (t : ℝ) (x y : Plane) :
    (standard.map bridge).real (sectionSet K t x y) = standard.real (survives K t x y) := by
  rw [Measure.real, Measure.map_apply bridge_meas (section_meas K t x y)]
  rfl

def joint (K : Body) (s t : ℝ) (x y : Plane) : Set (Plane × BridgePath × BridgePath) :=
  {q | q.2.1 ∈ sectionSet K s x (splitPoint s t x y q.1) ∧
    q.2.2 ∈ sectionSet K t (splitPoint s t x y q.1) y}

lemma joint_meas (K : Body) (s t : ℝ) (x y : Plane) :
    MeasurableSet (joint K s t x y) := by
  have h₁ : Continuous (fun q : Plane × BridgePath × BridgePath =>
      ((x, splitPoint s t x y q.1), q.2.1)) := by unfold splitPoint; fun_prop
  have h₂ : Continuous (fun q : Plane × BridgePath × BridgePath =>
      ((splitPoint s t x y q.1, y), q.2.2)) := by unfold splitPoint; fun_prop
  exact ((open_section K s).preimage h₁).measurableSet.inter
    ((open_section K t).preimage h₂).measurableSet

lemma joint_real (K : Body) (s t : ℝ) (x y : Plane) :
    ((standard.map endValue).prod ((standard.map bridge).prod (standard.map bridge))).real
      (joint K s t x y) =
      ∫ v : Plane, standard.real (survives K s x (splitPoint s t x y v)) *
        standard.real (survives K t (splitPoint s t x y v) y) ∂(standard.map endValue) := by
  let μ := standard.map endValue
  let ν := standard.map bridge
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map end_meas.aemeasurable
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map bridge_meas.aemeasurable
  let S := joint K s t x y
  have hm : MeasurableSet S := joint_meas K s t x y
  have hi : Integrable (S.indicator (1 : Plane × BridgePath × BridgePath → ℝ)) (μ.prod (ν.prod ν)) :=
    (integrable_const (1 : ℝ)).indicator hm
  change (μ.prod (ν.prod ν)).real S = _
  rw [← integral_indicator_one hm, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with v
  let z := splitPoint s t x y v
  change (∫ q, ((sectionSet K s x z) ×ˢ (sectionSet K t z y)).indicator
    (1 : BridgePath × BridgePath → ℝ) q ∂ν.prod ν) = _
  rw [integral_indicator_one ((section_meas _ _ _ _).prod (section_meas _ _ _ _)),
    measureReal_prod_prod, show ν = standard.map bridge from rfl, section_real, section_real]

end Polygon.CornerRate.Kernel.Split

