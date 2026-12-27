import Polygon.OrbitHexWaveSommerfeldSpatialKernels
import Polygon.OrbitSpatialNarrow

/-! Each admissible local operator is an explicit sector kernel.
The polygon order, time slab, and spatial refinement are arbitrary. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {K : Body} {C : Cutoff}
    {A : Layout N} {ρ h t : ℝ} {W : Slab} {p : space N}

theorem Layout.Valid.kernels
    (H : A.Valid K (displaced p) ρ) (S : A.Smooth) (G : Tail.Fan.NormalData K p)
    (L : Confined A ρ t W) (hc : Away C) (hh : 0 < h) :
    Window.Kernels (A.window p W C h t)
      (fun i => Region.slabKernel K W C h t (Tail.Fan.delta p (A.edge i))
        (centerFrame p (A.edge i)) (A.m i)) := by
  have hρ : 0 < ρ := by linarith [W.ordered,W.pos,L.short]
  refine Window.Family.kernels (δ:=fun i => Tail.Fan.delta p (A.edge i))
    (T:=fun i => centerFrame p (A.edge i)) (H.family G L hh) hc
    (fun i => G.gap _) (fun i => (center_preserving p _).measurable)
    (fun i => ⟨_,_,H.1 i⟩) (fun i => (S.smooth i).continuous.measurable) (fun i => ?_)
  let j := A.edge i
  let U := sector (displaced p) j
  refine ⟨U.smoothWindow (H.1 i) hρ W hc h t,fun v g hg => ?_⟩
  exact (U.weak_band (G.gap j) (center_preserving p j) (kernel_standard G j)
    (H.1 i) hρ W hc hh t v g hg).2

end Polygon.Transfer.NormalForm.Sectors
