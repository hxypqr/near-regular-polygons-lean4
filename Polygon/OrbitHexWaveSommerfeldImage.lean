import Polygon.OrbitHexWaveSommerfeldSlotFormula

/-! A single choice of reflected image at every site. The normalization,
spatial indicators and spectral weights are outside the supplied pulses. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N n : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

abbrev Pulse (S : Window.Schedule n) := Fin (S.degree+1) → Plane → Plane → ℝ → ℂ

variable (Y : Mesh P) (C D : Cutoff) (K : Body) (h : ℝ) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (G : Pulse S)

def imageField (z : CycleSpace S.degree) :=
  (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)).indicator
    (Y.A.spatialWeight w) z.1 * slotFrequency S C D z.2 *
    ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) * ∏ i, G i (z.1 (previous i)) (z.1 i) (z.2 i)

def imageIntegral := ∫ z, Y.imageField C D K h S w G z

end Polygon.Transfer.NormalForm.Sectors.Mesh

