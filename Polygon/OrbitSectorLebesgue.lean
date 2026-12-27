import Polygon.OrbitSectorRecursion
import Polygon.OrbitSectorDensity

/-! # Heat-density recursion for the killed one-dimensional bridge -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable (c : Cut) {h a b : ℝ}

theorem recurse_real (hh : 0 < h) (ha : 0 < a) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    g h (a-b) * loops.real (events h a b (insert c.point (I.image c.after)) S) =
      ∫ v in Ioi 0 ∩ S c.point, (g (h*c.a) (a-v) - g (h*c.a) (a+v)) *
        (g (h*c.b) (v-b) * loops.real (events (h*c.b) v b I (S ∘ c.after))) := by
  rw [recurse c hh ha I hm, normal_integral, ← integral_const_mul,
    ← integral_indicator (measurableSet_Ioi.inter (hm c.point))]
  conv_rhs => rw [mid_integral c hh a b]
  apply integral_congr_ae
  filter_upwards with z
  unfold firstWeight
  by_cases hz : mid c h a b z ∈ Ioi 0 ∩ S c.point
  · rw [indicator_of_mem hz,indicator_of_mem hz,← reflect,← mul_assoc (g h _),
      ← factor c hh]
    ring
  rw [indicator_of_notMem hz,indicator_of_notMem hz]
  ring

end Hinge.Tent.FourBridge.Scalar
end Polygon
