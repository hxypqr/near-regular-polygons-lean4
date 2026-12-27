import Polygon.BridgeFourDirection

/-! # A concrete joint bridge for the four-time comparison -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def joint (n : ℕ) [NeZero n] : Joint (excursion (Chord.slope n)) Ambient where
  W p := W p.1
  norm p := W_norm p.1
  M u p := supTest u p.1
  maximum u p := supTest_bound u p.1
  law u hu s hs := by
    have hc : Continuous (fun p => supTest u p) := continuous_peak.comp
      ((path_continuous _).comp paths_continuous)
    have hm : MeasurableSet {p | s ≤ supTest u p} := (isClosed_le continuous_const hc).measurableSet
    exact (forget.measureReal_preimage hm.nullMeasurableSet).trans (supTest_law u hu s hs)
  v := axis
  unit := axis_norm
  endpoint := direction
  onSphere ε p := point_norm (cosine_range ε p.2)
  meas := direction_meas
  T := reflect
  preserves := reflect_preserving
  flip p := by
    change b (reflect p).1 = -b p.1
    rw [b_eq,b_eq]
    exact scalarLoop.map_neg _
  fixed p := Z_eq rfl rfl
  even _ _ := rfl

end Polygon.Hinge.Tent.FourBridge
