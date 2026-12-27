import Polygon.CornerRateLaw
import Polygon.CornerRateGaussMesh

/-! Two independent copies of a scalar path as one planar path. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

abbrev Pair := RPath × RPath

def basis (i : Fin 2) : Plane := EuclideanSpace.single i 1

def xy (x y : ℝ) : Plane := x • basis 0 + y • basis 1

lemma xy_zero (x y : ℝ) : xy x y 0 = x := by
  simp [xy,basis]

lemma xy_one (x y : ℝ) : xy x y 1 = y := by
  simp [xy,basis]

lemma xy_inner (x y : ℝ) (v : Plane) :
    ⟪v,xy x y⟫ = x * v 0 + y * v 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [xy_zero,xy_one]

def planar : Pair →L[ℝ] BridgePath where
  toFun p := ⟨fun t => xy (p.1 t) (p.2 t),by unfold xy; fun_prop⟩
  map_add' p q := by
    ext t : 1
    change xy (p.1 t + q.1 t) (p.2 t + q.2 t) = xy (p.1 t) (p.2 t) + xy (q.1 t) (q.2 t)
    unfold xy
    module
  map_smul' c p := by
    ext t : 1
    change xy (c * p.1 t) (c * p.2 t) = c • xy (p.1 t) (p.2 t)
    unfold xy
    module
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Pair × T => xy (z.1.1 z.2) (z.1.2 z.2))
    unfold xy
    fun_prop

lemma planar_apply (p : Pair) (t : T) : planar p t = xy (p.1 t) (p.2 t) := rfl

def left (t : T) : Pair →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.fst ℝ RPath RPath)

def right (t : T) : Pair →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.snd ℝ RPath RPath)

def coord (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

lemma coord_apply (i : Fin 2) (x : Plane) : coord i x = x i := rfl

end Polygon.CornerRate.Construction
