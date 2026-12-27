import Polygon.OrbitWordParamConePair
import Polygon.OrbitHexWaveSommerfeldRealize

/-! # A formula for the time-localized sector operator from its two spatial rays -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory CornerRate Tail Transfer

def pulse (δ : ℝ) (T : Plane → Plane) (m : FilterMask) (v g : Ambient) : ℝ → ℂ :=
  Sector.pairing δ T (m.multiplier v) g

def explicitWindow (δ : ℝ) (T : Plane → Plane) (m : FilterMask) {D : Cutoff} (hD : Away D)
    (h ρ t : ℝ) : Operators Ambient :=
  realize (pairedWindow (pulse δ T m) hD h ρ t)

theorem retarded_window (S : Region) {δ : ℝ} (hd : δ ∈ Ioo 0 π)
    {T : Plane → Plane} (hT : MeasurePreserving T volume volume)
    (hk : ∀ a x y, S.kernel a x y = Sector.kernel δ a (T x) (T y))
    {m : FilterMask} {c : Plane} {r : ℝ} (hm : m.InBall c r) (hr : 0 < r)
    {ρ : ℝ} (hδ : 0 < ρ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    explicitWindow δ T m hD h ρ t = S.window m hD h ρ t :=
  S.realize_window (B := pulse δ T m) hm hr (S.retarded_eq hd hT hk hm hr) hδ hD h t

end Polygon.Hexagon.Packet.Spectral.Region
