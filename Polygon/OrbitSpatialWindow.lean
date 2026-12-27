import Polygon.OrbitHexWaveSommerfeldSlabChart
import Polygon.OrbitWordParamConeExact
import Polygon.OrbitSpatialFine

/-! # Physical time-frequency cutoffs in every polygonal chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

def Layout.window (A : Layout N) (p : space N) (W : Slab) (C : Cutoff) (h t : ℝ)
    (i : Fin A.count) : Operators Ambient :=
  Region.slab W C h t (Tail.Fan.delta p (A.edge i)) (centerFrame p (A.edge i)) (A.m i)

theorem Layout.Valid.window {K : Body} {p : space N} {h : ℝ} (H : A.Valid K (displaced p) ρ)
    (G : Tail.Fan.NormalData K p) {W : Slab} (hw : W.hi < 2*ρ)
    (hc : Away C) (hh : 0 < h) (t : ℝ) (i : Fin A.count) :
    A.window p W C h t i = padded K (Window.smooth K W hc h t) * (A.m i).multiplier := by
  have hρ : 0 < ρ := by linarith [W.ordered,W.pos]
  let j := A.edge i
  let S := sector (displaced p) j
  refine Eq.trans (b := S.smoothWindow (H.1 i) hρ W hc h t) ?_ ?_
  · apply Region.Represents.realized
    intro v g hg
    exact (S.weak_band (G.gap j) (center_preserving p j) (kernel_standard G j)
      (H.1 i) hρ W hc hh t v g hg).2
  apply Region.smooth_match
  intro u hu
  obtain ⟨Q,hQ,hg⟩ := H.2.2 i
  have he : ρ + |u| < 3*ρ := by
    rw [abs_of_pos (W.pos.trans hu.1)]
    linarith [hu.2]
  rw [(sector_near hQ).wave (H.1 i) hρ he]
  exact (hg.padded_cosine (H.1 i) hρ he).symm

end Polygon.Transfer.NormalForm.Sectors
