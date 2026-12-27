import Mathlib

/-! Existence of the real pre-Brownian process. Use the compact product
of extended real lines with the Borel sigma algebra. The prescribed
finite-dimensional distributions are closed conditions on its probability
measures, with the finite intersection property by projectivity. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace ProjectiveMotion
open BrownianReal

abbrev Cube := ℝ≥0 → EReal

local instance cubeSpace : MeasurableSpace Cube := borel Cube
local instance cubeBorel : BorelSpace Cube := ⟨rfl⟩

def take (I : Finset ℝ≥0) (x : Cube) (i : I) := x i.val
def inc (I : Finset ℝ≥0) (x : I → ℝ) (i : I) := (x i : EReal)
def extend (I : Finset ℝ≥0) (x : I → ℝ) (t : ℝ≥0) :=
  if h : t ∈ I then (x ⟨t,h⟩ : EReal) else 0

lemma ct (I : Finset ℝ≥0) : Continuous (take I) :=
  continuous_pi fun i => continuous_apply i.val

lemma ci (I : Finset ℝ≥0) : Continuous (inc I) :=
  continuous_pi fun i => continuous_coe_real_ereal.comp (continuous_apply i)

lemma ce (I : Finset ℝ≥0) : Continuous (extend I) := by
  apply continuous_pi
  intro t
  by_cases h : t ∈ I
  · simp only [extend,dif_pos h]
    exact continuous_coe_real_ereal.comp (continuous_apply _)
  · simp only [extend,dif_neg h]
    exact continuous_const

def event (I : Finset ℝ≥0) : Set (ProbabilityMeasure Cube) :=
  {ν | ν.map (ct I).measurable.aemeasurable =
    ProbabilityMeasure.map (⟨projectiveFamily I,inferInstance⟩ : ProbabilityMeasure (I → ℝ))
      (ci I).measurable.aemeasurable}

lemma closed (I : Finset ℝ≥0) : IsClosed (event I) :=
  isClosed_eq (ProbabilityMeasure.continuous_map (ct I)) continuous_const

def realize (J : Finset ℝ≥0) : ProbabilityMeasure Cube :=
  ProbabilityMeasure.map (⟨projectiveFamily J,inferInstance⟩ : ProbabilityMeasure (J → ℝ))
    (ce J).measurable.aemeasurable

lemma realizes {I J : Finset ℝ≥0} (h : I ⊆ J) : realize J ∈ event I := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((projectiveFamily J).map (extend J)).map (take I) =
    (projectiveFamily I).map (inc I)
  have he : take I ∘ extend J = inc I ∘ Finset.restrict₂ («π» := fun _ => ℝ) h := by
    ext x i
    simp [take,extend,inc,h i.property]
  rw [Measure.map_map (ct I).measurable (ce J).measurable,he,
    ← Measure.map_map (ci I).measurable (Finset.measurable_restrict₂ h),
    (measurePreserving_restrict_projectiveFamily h).map_eq]

lemma nonempty : (⋂ I, event I).Nonempty := by
  classical
  obtain ⟨ν,_,hν⟩ := (isCompact_univ (X := ProbabilityMeasure Cube)).inter_iInter_nonempty
    event closed (by
      intro U
      refine ⟨realize (U.biUnion id),mem_univ _,mem_iInter₂.mpr ?_⟩
      exact fun I hI => realizes fun i hi => Finset.mem_biUnion.mpr ⟨I,hI,hi⟩)
  exact ⟨ν,hν⟩

def evaluate (t : ℝ≥0) (x : Cube) := (x t).toReal

theorem pre_exists : ∃ μ : Measure Cube, IsPreBrownianReal evaluate μ := by
  obtain ⟨ν,hν⟩ := nonempty
  refine ⟨ν,⟨fun I => ?_⟩⟩
  have heq := mem_iInter.mp hν I
  unfold event at heq
  rw [mem_setOf_eq] at heq
  have h := congrArg ProbabilityMeasure.toMeasure heq
  change (ν : Measure Cube).map (take I) = (projectiveFamily I).map (inc I) at h
  let f := fun y : I → EReal => fun i => (y i).toReal
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    measurable_ereal_toReal.comp (measurable_pi_apply i)
  have he : f ∘ inc I = id := by ext x i; simp [f,inc]
  refine ⟨(hf.comp (ct I).measurable).aemeasurable,?_⟩
  change (ν : Measure Cube).map (f ∘ take I) = _
  rw [← Measure.map_map hf (ct I).measurable,h,
    Measure.map_map hf (ci I).measurable,he,Measure.map_id]

end ProjectiveMotion
end Polygon.CornerRate.Construction
