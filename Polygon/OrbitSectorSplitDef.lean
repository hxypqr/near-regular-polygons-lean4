import Polygon.OrbitSectorPositive

/-! # Normalized scalar bridges, observations and a single interior cut -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

abbrev Cut := Kernel.Split.Cut

def loops := standardReal.map scalarLoop

instance loops_prob : IsProbabilityMeasure loops :=
  Measure.isProbabilityMeasure_map scalarLoop.measurable.aemeasurable

lemma loops_law : MeasurePreserving scalarLoop standardReal loops :=
  ⟨scalarLoop.measurable,rfl⟩

def midpoint (c : Cut) (γ : RPath) := scalarLoop γ c.point / sqrt (c.a*c.b)

def pinned (h a b : ℝ) (γ : RPath) (t : Time) :=
  (1-t.val)*a + t.val*b - sqrt h * γ t

def mid (c : Cut) (h a b z : ℝ) :=
  c.b*a + c.a*b - sqrt (h*c.a*c.b)*z

def events (h a b : ℝ) (I : Finset Time) (S : Time → Set ℝ) : Set RPath :=
  {γ | (∀ t, 0 < pinned h a b γ t) ∧ ∀ t ∈ I, pinned h a b γ t ∈ S t}

end Hinge.Tent.FourBridge.Scalar
end Polygon
