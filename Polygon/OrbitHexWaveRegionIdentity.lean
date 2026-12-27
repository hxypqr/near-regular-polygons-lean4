import Polygon.OrbitHexWaveRegionBody
import Polygon.OrbitHexWaveRegionLimit
import Polygon.OrbitHexWaveRegionCharts

/-! The canonical wave on a possibly unbounded convex region is
characterized through its Gaussian time averages by the killed
Brownian bridge density. The identity holds on arbitrary masked L²
data, with no boundary conditions on the spatial mask. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Set Metric Tail CornerRate.Kernel Weierstrass

theorem heat_identity (S : Region) {c : Plane} {r a : ℝ} {m : FilterMask}
    (hm : m.InBall c r) (hr : 0 < r) (ha : 0 < a) (v : Ambient) :
    ∀ᵐ x ∂volume, (∫ t, coeff a t • S.wave m t v) x =
      ∫ y, (S.kernel a x y:ℂ) * (m.multiplier v) y := by
  obtain ⟨φ,hφ,hx⟩ := (tendstoInMeasure_of_tendsto_Lp
    (S.average_limit hm hr ha v)).exists_seq_tendsto_ae
  filter_upwards [hx,ae_all_iff.mpr (fun n =>
    body_kernel (S.cap n) ha (m.multiplier v))] with x ht he
  have hz := (S.row_limit ha (m.multiplier v) (hm.integrable v) x).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique ht (hz.congr' (Eventually.of_forall fun n => (he (φ n)).symm))

end Polygon.Hexagon.Packet.Spectral.Region
