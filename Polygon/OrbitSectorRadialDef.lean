import Polygon.OrbitSectorSplitDef

/-! # Three independent loops and their radial observations -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def loops := Scalar.loops.prod (Scalar.loops.prod Scalar.loops)

instance loops_prob : IsProbabilityMeasure loops := by unfold loops; infer_instance

def eval (γ : Other) (t : Time) : Space := WithLp.toLp 2 (γ.1 t,planar γ.2 t)

def pinned (h : ℝ) (u v : Space) (γ : Other) (t : Time) : Space :=
  (1-t.val) • u + t.val • v + sqrt h • eval γ t

def events (h : ℝ) (u v : Space) (I : Finset Time) (S : Time → Set ℝ) : Set Other :=
  {γ | ∀ t ∈ I, ‖pinned h u v γ t‖ ∈ S t}

def g (h : ℝ) (x : Space) : ℝ := ((sqrt (2*π*h))⁻¹)^3 * exp (-(‖x‖^2)/(2*h))

end Hinge.Tent.FourBridge.Radial
end Polygon
