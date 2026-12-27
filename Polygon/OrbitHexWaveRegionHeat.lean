import Polygon.OrbitHexWaveRegion
import Polygon.CornerRateKernelTheorem

/-! Monotone convergence of the killed Gaussian kernels under exhaustion.
A continuous sample path stays in a bounded set for its entire lifetime. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Set Metric CornerRate CornerRate.Kernel
open Polygon.CornerRate.Construction Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable (S : Region)

def bridges (a : ℝ) (x y : Plane) : Set Construction.Pair :=
  {p | ∀ u : Motion.Time,
    x + u.val • (y-x) + √(2*a) • pin (planar p) u ∈ interior S.pts}

def kernel (a : ℝ) (x y : Plane) :=
  exp (-(dist x y)^2/(4*a)) / (4*π*a) * standard.real (S.bridges a x y)

lemma bridges_mono (a : ℝ) (x y : Plane) :
    Monotone (fun n => survives (S.cap n) a x y) := by
  intro i j hij p hp u
  refine interior_mono ?_ (hp u)
  intro z hz
  exact ⟨hz.1,closedBall_subset_closedBall
    (add_le_add_left (Nat.cast_le.mpr hij : (i:ℝ) ≤ j) 1) hz.2⟩

lemma bridges_union (a : ℝ) (x y : Plane) :
    (⋃ n, survives (S.cap n) a x y) = S.bridges a x y := by
  ext p
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    intro u
    exact interior_mono (show (S.cap n).pts ⊆ S.pts from inter_subset_left) (hn u)
  intro hp
  let F := fun u : Motion.Time => x + u.val • (y-x) + √(2*a) • pin (planar p) u
  have hF : Continuous F := by unfold F;fun_prop
  obtain ⟨R,hR⟩ := (isCompact_range hF).isBounded.subset_ball S.center
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine mem_iUnion.mpr ⟨n,fun u => ?_⟩
  change F u ∈ interior (S.pts ∩ closedBall S.center ((n:ℝ)+1))
  rw [interior_inter]
  have hd : dist (F u) S.center < R := mem_ball.mp (hR (mem_range_self u))
  exact ⟨hp u,mem_interior_iff_mem_nhds.mpr
    (closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith)))⟩

theorem kernel_limit (a : ℝ) (x y : Plane) :
    Tendsto (fun n => killed (S.cap n) a x y) atTop (𝓝 (S.kernel a x y)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have ht := tendsto_measure_iUnion_atTop (μ:=standard) (S.bridges_mono a x y)
  rw [S.bridges_union a x y] at ht
  exact tendsto_const_nhds.mul ((ENNReal.tendsto_toReal (measure_ne_top standard _)).comp ht)

end Polygon.Hexagon.Packet.Spectral.Region
