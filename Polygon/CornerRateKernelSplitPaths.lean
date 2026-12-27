import Polygon.CornerRateKernelSplitScalar
import Polygon.CornerRateKernelSplitBridge

/-! The two independent unit bridges and the independent normal vector
that determines their common spatial endpoint. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

namespace Cut
variable (c : Cut)

def normal (p : Construction.Pair) : Plane :=
  c.mix (endValue (c.firstPair p), endValue (c.secondPair p))

def triple (p : Construction.Pair) : Plane × BridgePath × BridgePath :=
  (c.normal p, bridge (c.firstPair p), bridge (c.secondPair p))

theorem triple_law :
    MeasurePreserving c.triple standard
      ((standard.map endValue).prod ((standard.map bridge).prod (standard.map bridge))) :=
  by
    unfold triple normal
    simpa only [Function.comp_def] using c.pair_bridge_preserving.comp c.pair_law

lemma planar_first (p : Construction.Pair) (u : T) :
    planar (c.firstPair p) u = (√c.a)⁻¹ • planar p (c.before u) := by
  ext i
  fin_cases i <;> simp [planar_apply, firstPair, first_apply, xy_zero, xy_one]

lemma planar_second (p : Construction.Pair) (u : T) :
    planar (c.secondPair p) u =
      (√c.b)⁻¹ • (planar p (c.after u) - planar p c.point) := by
  ext i
  fin_cases i <;> simp [planar_apply, secondPair, second_apply, xy_zero, xy_one]

lemma bridge_first (p : Construction.Pair) (u : T) :
    √c.a • bridge (c.firstPair p) u =
      planar p (c.before u) - u.val • planar p c.point := by
  change √c.a • (planar (c.firstPair p) u - u.val • planar (c.firstPair p) endpoint) = _
  rw [planar_first, planar_first, before_end, smul_sub, smul_comm √c.a u.val,
    smul_inv_smul₀ (sqrt_pos.mpr c.ha).ne', smul_inv_smul₀ (sqrt_pos.mpr c.ha).ne']

lemma bridge_second (p : Construction.Pair) (u : T) :
    √c.b • bridge (c.secondPair p) u = planar p (c.after u) - planar p c.point -
      u.val • (planar p endpoint - planar p c.point) := by
  change √c.b • (planar (c.secondPair p) u - u.val • planar (c.secondPair p) endpoint) = _
  rw [planar_second, planar_second, after_end, smul_sub, smul_comm √c.b u.val,
    smul_inv_smul₀ (sqrt_pos.mpr c.hb).ne', smul_inv_smul₀ (sqrt_pos.mpr c.hb).ne']

lemma normal_apply (p : Construction.Pair) :
    c.normal p = c.mix ((√c.a)⁻¹ • planar p c.point,
      (√c.b)⁻¹ • (planar p endpoint - planar p c.point)) := by
  unfold normal endValue
  rw [planar_first, planar_second, before_end, after_end]

end Cut
end Polygon.CornerRate.Kernel.Split

