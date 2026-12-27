import Polygon.OrbitSpatialWaveSourceBound

/-! # Free-space jets of windowed waves -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


def TubeJet (u v : ℝ → Ambient) (t : ℝ) (x : Plane) (r ε : ℝ) : Prop :=
  ∃ (φ : Plane → ℂ) (d g : Ambient), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    Function.support φ ⊆ ball x r ∧ (⇑(u t) =ᵐ[volume] φ) ∧ (⇑d =ᵐ[volume] lapC φ) ∧
    HasDerivAt u (v t) t ∧ HasDerivAt v (g+d) t ∧ ‖g‖ ≤ ε ∧
    (∀ᵐ p ∂volume, p ∉ ball x r → (v t) p = 0)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

