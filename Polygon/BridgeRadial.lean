import Polygon.BridgeExperiment

/-! Construct the radial coupling with an arbitrary random unit endpoint. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Set Real Topology MeasureTheory Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radial (v w : E) (ε : ℝ) (Z : C(Time,E)) : Curve :=
  ⟨fun t => ‖Z t + ε • ((1-t.val) • v + t.val • w)‖,by fun_prop⟩

lemma radial_dist (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ε : ℝ) (he : 0 ≤ ε)
    (Z : C(Time,E)) : dist (radial v w ε Z) (radius Z) ≤ ε := by
  refine (ContinuousMap.dist_le he).mpr fun t => ?_
  rw [Real.dist_eq]
  exact radial_coupling (Z t) t.property he hv hw

theorem continuous_radial (v : E) (ε : ℝ) :
    Continuous (fun p : E × C(Time,E) => radial v p.1 ε p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (E × C(Time,E)) × Time =>
    ‖p.1.2 p.2 + ε • ((1-p.2.val) • v + p.2.val • p.1.1)‖)
  fun_prop

end Polygon.Hinge.Tent
