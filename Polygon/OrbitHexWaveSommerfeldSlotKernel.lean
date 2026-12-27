import Polygon.OrbitHexWaveSommerfeldSchedule
import Polygon.OrbitHexWaveSommerfeldLabeled
import Polygon.OrbitSpatialGates

/-! The slot label chooses a single or double aperture and its cutoff.
Every term in the exterior spatial resolution has the actual polygonal
sector kernel of that slot. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {K : Body} {C D : Cutoff} {p : space N}
    {Z : Slab} {h t : ℝ} {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

namespace Mesh

variable (Y : Mesh P)

abbrev Tag := TimeSlot × Fin Y.A.count

def slotOp (p : space N) (Z : Slab) (C D : Cutoff) (h : ℝ) (a : Y.Tag) :=
  Y.A.window p (a.1.aperture Y.W Z) (a.1.bandpass C D) h (a.1.instant P.t) a.2

def slotKernel (K : Body) (p : space N) (Z : Slab) (C D : Cutoff) (h : ℝ) (a : Y.Tag) :=
  Y.A.kernel K p (a.1.aperture Y.W Z) (a.1.bandpass C D) h (a.1.instant P.t) a.2

def slotDensity (K : Body) (p : space N) (Z : Slab) (C D : Cutoff) (h : ℝ) (a : Y.Tag) :=
  Y.A.density K p (a.1.aperture Y.W Z) (a.1.bandpass C D) h (a.1.instant P.t) a.2

lemma slot_confined (hz : Confined Y.A P.radius (P.t+P.t) Z) (a : TimeSlot) :
    Confined Y.A P.radius (a.instant P.t) (a.aperture Y.W Z) := by
  unfold TimeSlot.instant TimeSlot.aperture
  by_cases hi : a.width = 1
  · rw [if_pos hi,if_pos hi]
    exact Y.confined
  rw [if_neg hi,if_neg hi]
  exact hz

theorem slot_kernels (H : Y.A.Valid K (displaced p) P.radius) (G : Tail.Fan.NormalData K p)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) (hh : 0 < h) :
    Kernels (Y.slotOp p Z C D h) (Y.slotKernel K p Z C D h) := fun a =>
  H.kernels Y.fine.smooth G (Y.slot_confined hz a.1) (a.1.bandpass_away hc hd) hh a.2

theorem slot_sum (H : Y.A.Valid K (displaced p) P.radius) (G : Tail.Fan.NormalData K p)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) (hh : 0 < h)
    (r : ℝ) (a : TimeSlot) :
    ∑ j, Y.farMask r j • Y.slotOp p Z C D h (a,j) =
      doubleSteps Y.W Z hc hd P.t a K h * Y.exteriorMult r := by
  have hf := (H.family G (Y.slot_confined hz a) hh).slab_eq (a.bandpass_away hc hd)
  rw [TimeSlot.wave_eq,exteriorMult,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm]
  exact congrArg (Y.farMask r j • ·) (hf j)

end Mesh
end Polygon.Transfer.NormalForm.Sectors

