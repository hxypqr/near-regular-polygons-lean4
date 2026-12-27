import Polygon.OrbitSectorRadialDef
import Polygon.OrbitSectorSplit

/-! # Simultaneously splitting the three scalar loops -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

private lemma regroup {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    (σ : Measure D) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  have h₂ := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν ρ σ).symm _)
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν σ)
  have h₅ := (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm _
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

abbrev Triple := ℝ × ℝ × ℝ

def normal : Measure Triple :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

instance normal_prob : IsProbabilityMeasure normal := by unfold normal; infer_instance

def looped (γ : Other) : Other :=
  (scalarLoop γ.1,scalarLoop γ.2.1,scalarLoop γ.2.2)

theorem looped_law : MeasurePreserving looped otherLaw loops :=
  Scalar.loops_law.prod (Scalar.loops_law.prod Scalar.loops_law)

variable (c : Scalar.Cut)

def first (γ : Other) : Other :=
  looped (c.first γ.1,c.first γ.2.1,c.first γ.2.2)

def second (γ : Other) : Other :=
  looped (c.second γ.1,c.second γ.2.1,c.second γ.2.2)

def midpoint (γ : Other) : Triple :=
  (Scalar.midpoint c γ.1,Scalar.midpoint c γ.2.1,Scalar.midpoint c γ.2.2)

theorem split_law : MeasurePreserving
    (fun γ => (midpoint c γ,first c γ,second c γ)) otherLaw (normal.prod (loops.prod loops)) := by
  let ν := Scalar.loops
  let μ := gaussianReal 0 1
  have h := Scalar.split_law c
  have h₁ := (regroup μ (ν.prod ν) μ (ν.prod ν)).comp (h.prod h)
  have h₂ := ((MeasurePreserving.id (μ.prod μ)).prod (regroup ν ν ν ν)).comp h₁
  have h₃ := (regroup μ (ν.prod ν) (μ.prod μ) ((ν.prod ν).prod (ν.prod ν))).comp (h.prod h₂)
  have h₄ := (MeasurePreserving.id normal).prod (regroup ν ν (ν.prod ν) (ν.prod ν))
  exact h₄.comp h₃

theorem second_law : MeasurePreserving
    (fun γ => (midpoint c γ,second c γ)) otherLaw (normal.prod loops) :=
  ((MeasurePreserving.id normal).prod
    (measurePreserving_snd (μ:=loops) (ν:=loops))).comp (split_law c)

end Hinge.Tent.FourBridge.Radial
end Polygon
