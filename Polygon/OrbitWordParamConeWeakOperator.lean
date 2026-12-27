import Polygon.OrbitWordParamConeWeakPair
import Polygon.OrbitWordParamConeOperator

/-! # A compact time test of a true sector wave as an ordinary spatial integral -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory CornerRate CornerRate.Angle.Sommerfeld

theorem weak_pair (S : Region) {δ : ℝ} (hd : δ ∈ Ioo 0 π)
    {T : Plane → Plane} (hT : MeasurePreserving T volume volume)
    (hk : ∀ a x y, S.kernel a x y = Sector.kernel δ a (T x) (T y))
    {m : FilterMask} {c : Plane} {r : ℝ} (hm : m.InBall c r) (hr : 0 < r)
    (v g : Ambient) (hg : Integrable g volume) (J : Sector.Test) :
    (∫ t in J.span, J.φ t * observer g (S.wave m t v)) =
      J.pair δ T (m.multiplier v) g := by
  have he := S.retarded_eq hd hT hk hm hr v g hg
  have hc : Continuous (fun t => observer g (S.wave m t v)) :=
    (observer g).continuous.comp (S.wave_strong hm hr v)
  have ht (t) : HasDerivAt (fun t => observer g (anti (fun s => S.wave m s v) t))
      (observer g (S.wave m t v)) t :=
    ((observer g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (anti_deriv (S.wave_strong hm hr v) t)
  rw [J.parts hc ht,← J.weak_formula hd hT.measurable
    (Lp.stronglyMeasurable (m.multiplier v)).measurable (hm.integrable v)
    (Lp.stronglyMeasurable g).measurable hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset J.subset he] with t h
  rw [h]

end Polygon.Hexagon.Packet.Spectral.Region
