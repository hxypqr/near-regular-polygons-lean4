import Polygon.OrbitSquareRayRemainder
import Polygon.OrbitSquareDimensionSlice

/-! The weighted curves used to probe square splittings. The three
linear shape parameters have weight two and the remaining two have
weight one. Only four continuous derivatives are used. -/

noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology Set Wave OrbitMetric
open scoped ContDiff

def curve (x : Params) (t : ℝ) : Slice :=
  chart ![t^2*x 0,t^2*x 1,t^2*x 2,t*x 3,t*x 4]

def velocity (x : Params) (t : ℝ) : Slice :=
  chart ![t*x 0,t*x 1,t*x 2,x 3,x 4]

lemma curve_smul (x : Params) (t : ℝ) : curve x t = t • velocity x t := by
  rw [curve, velocity, ← map_smul]
  apply congrArg chart
  funext i
  fin_cases i <;> simp <;> ring

lemma velocity_continuous (x : Params) : Continuous (velocity x) := by
  have he : velocity x = fun t : ℝ =>
      t • chart ![x 0,x 1,x 2,0,0] + chart ![0,0,0,x 3,x 4] := by
    funext t
    rw [velocity, ← map_smul, ← map_add]
    apply congrArg chart
    funext i
    fin_cases i <;> simp
  rw [he]
  exact (continuous_id.smul continuous_const).add continuous_const

lemma curve_continuous (x : Params) : Continuous (curve x) := by
  rw [funext (curve_smul x)]
  exact continuous_id.smul (velocity_continuous x)

@[simp] lemma curve_zero (x : Params) : curve x 0 = 0 := by
  rw [curve_smul, zero_smul]

lemma curve_tendsto (x : Params) : Tendsto (curve x) (𝓝 0) (𝓝 0) := by
  simpa only [curve_zero] using (curve_continuous x).tendsto 0

lemma degree_mem {V : Type} [AddCommGroup V] [Module ℝ V] {d : ℕ} {f : V → ℝ}
    (hf : Grid.Degree d f) : f ∈ polys V := by
  induction hf with
  | const _ b => exact (polys V).algebraMap_mem b
  | add _ _ i j => exact (polys V).add_mem i j
  | scale b _ i => exact (polys V).mul_mem ((polys V).algebraMap_mem b) i
  | mul L _ i => exact (polys V).mul_mem (Algebra.subset_adjoin (Set.mem_range_self L)) i

theorem jet_mem (f : Slice → ℝ) : Wave.jet 4 f ∈ polys Slice :=
  (polys Slice).sum_mem fun j _ => degree_mem (Wave.part_degree f j)

theorem jet_limit {f : Slice → ℝ} (hf : ContDiffAt ℝ (4:ℕ) f 0) (x : Params) :
    Tendsto (fun t : ℝ => (f (curve x t) - Wave.jet 4 f (curve x t)) / t^4)
      (𝓝[≠] 0) (𝓝 0) := by
  simp_rw [curve_smul]
  exact velocity_limit hf (velocity_continuous x).continuousAt

end Polygon.OrbitFactor.Quad.Weighted
