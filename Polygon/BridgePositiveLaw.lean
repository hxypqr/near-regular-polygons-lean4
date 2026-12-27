import Polygon.BridgeMeridian
import Polygon.BridgeSphericalIdentity
import Polygon.BridgeFiniteInverse

/-! # The positive bridge is the endpoint mixture of radial bridges

No restrictions are imposed on the observation times beyond lying
strictly between the endpoints. The path law therefore holds on the
entire Borel sigma algebra of continuous functions. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

variable {n : ℕ} [NeZero n] {R : Body}

open Spherical

theorem finite_law : FiniteBridge := by
  intro ε he I S hi hm
  have h := spherical_identity I hi one_pos he he (ε • axis)
    (by rw [norm_smul,axis_norm,Real.norm_of_nonneg he.le,mul_one]) S hm
  unfold Spherical.average at h
  rw [sampled_surface he I hi hm] at h
  exact mul_left_cancel₀ (show Scalar.g 1 (ε-ε) ≠ 0 from
    (show 0 < Scalar.g 1 (ε-ε) by unfold Scalar.g; positivity).ne') h.symm

theorem positive_law : PositiveBridge := finite_law.positive_bridge_law
theorem conditioned : Conditioned := positive_law.conditioned

theorem polygon_comparison (hn : 3 ≤ n) (hR : Regular n R) :
    SideKernel.BridgeComparison n R := conditioned.comparison hn hR

theorem wedge_formula (hn : 3 ≤ n) :
    Wedge.Formula (joint n) ((n:ℝ)/(n-2:ℝ)) := conditioned.wedge hn

end Polygon.Hinge.Tent.FourBridge
