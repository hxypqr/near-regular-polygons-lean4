import Polygon.OrbitWordParamConeSlotPaths
import Polygon.OrbitHexWaveSommerfeldImage
import Polygon.OrbitHexWaveSommerfeldSlotBox

/-! # Signed direct images in the normalized spectral slot field -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N n : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {len : ℝ} {P : Subdivision hn hR len} {C D : Cutoff} {K : Body} {ρ d : ℝ}

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (L : Fin (S.degree+1) → Beam N)



def beamTimes (P : Subdivision hn hR len) (S : Window.Schedule (P.n+1)) :=
  fun i => (S.label i).instant P.t

def reflected (p : space N) (h : ℝ) (l : Fin (S.degree+1) → Beam.Image) : Pulse S :=
  Beam.signed L (Y.slotApertures Z S) p h (beamTimes P S) l

lemma bare_actual (he : ∀ i, (L i).edge = Y.A.edge (w i))
    (p : space N) (h : ℝ) (z : CycleSpace S.degree) :
    Y.slotBare Z p h S w z.1 z.2 =
      ∏ i, (L i).actual (Y.slotApertures Z S i) p (z.1 (previous i)) (z.1 i)
        h (z.2 i) (beamTimes P S i) := by
  simp only [slotBare,Beam.actual,he,beamTimes]

lemma reflected_sum (C D : Cutoff) (K : Body) (p : space N) (h : ℝ)
    (z : CycleSpace S.degree) :
    (∑ l ∈ Beam.choices L, Y.imageField C D K h S w (Y.reflected Z S L p h l) z) =
      (Y.slotPacket C D K p S w).amplitude z *
      ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) *
      Beam.paths L (Y.slotApertures Z S) p (fun i => z.1 (previous i)) z.1 h z.2 (beamTimes P S) := by
  rw [Beam.paths,Finset.mul_sum]
  rfl

def coversBeams (d : ℝ) : Prop :=
  ∀ X : SlotSites S, (∀ i, X i ∈ Y.A.supports (w i)) → ∀ i,
    X (previous i) ∈ Metric.closedBall (L i).start d ∧ X i ∈ Metric.closedBall (L i).stop d

lemma support_inside (hx : Y.coversBeams S w L d)
    {a b : ℝ} (ha : 0 < a)
    (hab : ∀ i : TimeSlot, ∀ q, (i.bandpass C D).band.weight q ≠ 0 → q ∈ Icc a b)
    {p : space N} {z : CycleSpace S.degree}
    (hz : (Y.slotPacket C D K p S w).amplitude z ≠ 0) :
    Beam.Inside L d K (fun i => z.1 (previous i)) z.1 ∧ ∀ i, |z.2 i| ∈ Icc a b := by
  have hm := Y.slot_support hz
  constructor
  · intro i
    have hu := hx z.1 (fun j => (hm j).2.1) i
    exact ⟨hu.1,(hm (previous i)).1,hu.2,(hm i).1⟩
  intro i
  have hh := hab _ _ (hm i).2.2
  rwa [abs_of_pos (ha.trans_le hh.1)]

end Polygon.Transfer.NormalForm.Sectors.Mesh
