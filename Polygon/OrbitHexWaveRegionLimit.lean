import Polygon.OrbitHexWaveRegionHeat
import Polygon.OrbitHexWaveRegionAverage
import Polygon.OrbitHexWaveRegionWave

/-! Independent passages to the limit for Gaussian time averages in L²
and killed Brownian kernels acting on compactly supported data. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Set Metric Tail CornerRate.Kernel

variable {c : Plane} {m : FilterMask} {r a : ℝ}

theorem FilterMask.InBall.integrable (hm : m.InBall c r) (v : Ambient) :
    Integrable (m.multiplier v) volume := by
  have hi := ((Lp.memLp (m.multiplier v)).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall c r)
  refine (hi.integrable_indicator measurableSet_closedBall).congr ?_
  filter_upwards [hm,m.clip_ae v] with p hp he
  by_cases h : p ∈ closedBall c r
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  exact (he.trans (by rw [hp (lt_of_not_ge fun hh => h (mem_closedBall.mpr hh)),zero_mul])).symm

namespace Region
open Weierstrass
variable (S : Region)

lemma row_limit (ha : 0 < a) (z : Ambient) (hz : Integrable z volume) (x : Plane) :
    Tendsto (fun n => ∫ y, (killed (S.cap n) a x y:ℂ) * z y) atTop
      (𝓝 (∫ y, (S.kernel a x y:ℂ) * z y)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun y => (1/(4*π*a)) * ‖z y‖) ?_ (hz.norm.const_mul _) ?_ ?_
  · intro n
    exact ((measurable_row (S.cap n) a x).complex_ofReal.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable z))
  · intro n
    exact ae_of_all _ fun y => by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (upper (S.cap n) ha x y) (norm_nonneg _)
  exact ae_of_all _ fun y =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (S.kernel_limit a x y)).mul_const _

theorem average_limit (hm : m.InBall c r) (hr : 0 < r) (ha : 0 < a) (z : Ambient) :
    Tendsto (fun n => padded (S.cap n) (Weierstrass.average (S.cap n) ha) (m.multiplier z)) atTop
      (𝓝 (∫ t, coeff a t • S.wave m t z)) := by
  simp_rw [padded_average]
  let v := m.multiplier z
  refine tendsto_integral_of_dominated_convergence (fun t => ‖coeff a t‖ * (2*‖v‖)) ?_
    ((coeff_integrable ha).norm.mul_const _) ?_ ?_
  · intro n
    let K := S.cap n
    have hc : Continuous (fun t => padded K (doubleCos K t) v) :=
      (Spectral.closed K).subtypeL.continuous.comp
        (doubleCos_continuous K ((Spectral.closed K).orthogonalProjectionOnto v))
    exact (coeff_integrable ha).aestronglyMeasurable.smul hc.aestronglyMeasurable
  · intro n
    let K := S.cap n
    refine ae_of_all _ fun t => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((doubleCos_norm K ((Spectral.closed K).orthogonalProjectionOnto v) t).trans
        (mul_le_mul_of_nonneg_left ((Spectral.closed K).norm_orthogonalProjectionOnto_apply_le v)
          (by norm_num))) (norm_nonneg _)
  exact ae_of_all _ fun t => (S.wave_limit hm hr t z).const_smul _

end Region
end Polygon.Hexagon.Packet.Spectral
