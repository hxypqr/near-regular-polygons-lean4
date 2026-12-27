import Polygon.CornerRateKernelSplitJoin

/-! # Subdivision of Brownian-bridge survival

For any two positive durations, integrate over a standard Gaussian plane
vector to obtain the product of the two conditional survival probabilities.
The center and covariance scaling are included in `splitPoint`. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

theorem split_survival (K : Body) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    standard.real (survives K (s+t) x y) =
      ∫ v : Plane, standard.real (survives K s x (splitPoint s t x y v)) *
        standard.real (survives K t (splitPoint s t x y v) y)
        ∂(standard.map (fun p => planar p endpoint)) := by
  rw [Split.subdivide hs ht]
  have h := (Split.cut hs ht).triple_law.measure_preimage
    (Split.joint_meas K s t x y).nullMeasurableSet
  exact (congrArg ENNReal.toReal h).trans (Split.joint_real K s t x y)

end Polygon.CornerRate.Kernel

