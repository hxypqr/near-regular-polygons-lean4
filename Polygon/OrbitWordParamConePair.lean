import Polygon.OrbitWordParamConePairing
import Polygon.OrbitHexWaveSommerfeldObserver

/-! # Identification of the polygonal sector pulse with the physical wave primitive -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory CornerRate CornerRate.Angle.Sommerfeld

theorem retarded_eq (S : Region) {δ : ℝ} (hd : δ ∈ Ioo 0 π)
    {T : Plane → Plane} (hT : MeasurePreserving T volume volume)
    (hk : ∀ a x y, S.kernel a x y = Sector.kernel δ a (T x) (T y))
    {m : FilterMask} {c : Plane} {r : ℝ} (hm : m.InBall c r) (hr : 0 < r)
    (v g : Ambient) (hg : Integrable g volume) :
    Sector.pairing δ T (m.multiplier v) g =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun t => observer g (anti (fun s => S.wave m s v) t)) := by
  have h (a : ℝ) (ha : 0 < a) := Sector.pairing_heat hd ha hT
    (Lp.stronglyMeasurable (m.multiplier v)).measurable (hm.integrable v)
    (Lp.stronglyMeasurable g).measurable hg
  simp_rw [observer_apply]
  apply testing_unique_complex (fun a ha => (h a ha).1) (fun a ha => (S.anti_pair hm hr v g ha).1)
  intro a ha
  rw [(h a ha).2,(S.anti_pair hm hr v g ha).2]
  simp_rw [hk]

end Polygon.Hexagon.Packet.Spectral.Region
