import Polygon.TailArcNormals
import Polygon.CornerRateKernelTheorem
import Polygon.CornerRateSteiner

/-! The expected pinned-path fan sum gives the classical angle coefficient
of a marked polygon. Only the heat coefficient of tangential polygons is
used as an external hypothesis. Analyticity of the explicit angle sum is
independent of this hypothesis. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

open MeasureTheory Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def angleCoeff (p : space n) : ℝ :=
  ∑ i, (Angles.ratio (delta p i) - 1 / Angles.ratio (delta p i)) / 24

def angleMean (p : space n) : ℝ :=
  let L := Construction.standardLaw Kernel.heat_diagonal
  (∫ z, fanSum (theta p) (delta p) (L.path z) ∂L.μ) / (2*π)

def angleBounds (K : Body) :
    Bounds (Construction.standardLaw Kernel.heat_diagonal) K :=
  (Classical.choice (planar_measure.planar.fans K)).data.bounds
    (Construction.standardMotion Kernel.heat_diagonal).compact
    (Construction.standardProjection Kernel.heat_diagonal)

theorem angle_from_order {p : space n} (F : Cyclic (theta p) (delta p))
    (hc : ClassicalPolygon) : angleMean p = angleCoeff p := by
  have he := hc.identify F (angleBounds F.tangentBody)
    (Construction.standardMotion Kernel.heat_diagonal).compact
  unfold angleMean angleCoeff
  dsimp only
  rw [he, mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]

theorem NormalData.angle_eq {K : Body} {p : space n} (h : NormalData K p)
    (hc : ClassicalPolygon) : angleMean p = angleCoeff p :=
  angle_from_order h.order hc

theorem angle_identify (hn : 3 ≤ n) (hc : ClassicalPolygon) :
    angleMean (n := n) =ᶠ[𝓝 0] angleCoeff := by
  filter_upwards [normal_order hn] with p hp
  exact angle_from_order hp.order hc

lemma ratio_analytic (hn : 3 ≤ n) (i : Fin n) :
    AnalyticAt ℝ (fun p : space n => Angles.ratio (delta p i)) 0 := by
  have hd : 0 < 1 - delta (0 : space n) i / π := by
    rw [delta_zero hn]
    exact sub_pos.mpr ((div_lt_one pi_pos).mpr (turn_mem hn).2)
  have he : ContDiffAt ℝ ω (fun p : space n => 1 - delta p i / π) 0 :=
    contDiffAt_const.sub ((delta_analytic hn i).contDiffAt.div_const π)
  exact (he.inv hd.ne').analyticAt

theorem angle_analytic (hn : 3 ≤ n) : AnalyticAt ℝ (angleCoeff (n := n)) 0 := by
  have he : ContDiffAt ℝ ω (angleCoeff (n := n)) 0 := by
    unfold angleCoeff
    apply ContDiffAt.sum
    intro i _
    have hi : 0 < Angles.ratio (delta (0 : space n) i) := by
      rw [Angles.ratio, delta_zero hn]
      exact inv_pos.mpr (sub_pos.mpr ((div_lt_one pi_pos).mpr (turn_mem hn).2))
    have hh : ContDiffAt ℝ ω (fun p : space n => Angles.ratio (delta p i)) 0 :=
      (ratio_analytic hn i).contDiffAt
    exact (hh.sub (contDiffAt_const.div hh hi.ne')).div_const 24
  exact he.analyticAt

theorem angleMean_analytic (hn : 3 ≤ n) (hc : ClassicalPolygon) :
    AnalyticAt ℝ (angleMean (n := n)) 0 :=
  (angle_analytic hn).congr (angle_identify hn hc).symm

end Polygon.Tail.Fan

