import Polygon.OrbitWordParamConeRadialRay
import Polygon.OrbitWordParamConeSlotBeam

/-! # Exact radial restrictions of a physical moving retarded sector pulse -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}



open CornerRate.Sector
variable (L : Beam N) (W : Slab)

def stretch (z : space N) (r : ℝ) (x : Plane) :=
  point (L.edge+1) z + r • (x - point (L.edge+1) z)

lemma centered_stretch (z : space N) (r : ℝ) (x : Plane) :
    centerFrame z L.edge (L.stretch z r x) = r • centerFrame z L.edge x := by
  rw [centerFrame,Region.polarFrame,Region.polarFrame,stretch,add_sub_cancel_left,map_smul]

theorem actual_radial (G : Tail.Fan.NormalData K z)
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h p t : ℝ) :
    L.actual W z (L.stretch z r x) (L.stretch z s y) h p t =
      W.radialPair (Tail.Fan.delta z L.edge) (azimuth (centerFrame z L.edge x))
        (azimuth (centerFrame z L.edge y)) (r*dist x (point (L.edge+1) z))
        (s*dist y (point (L.edge+1) z)) h p t := by
  have hu := (in_sector G L.edge x).mp (interior_mono (body_sector G L.edge) hx)
  have hv := (in_sector G L.edge y).mp (interior_mono (body_sector G L.edge) hy)
  rw [actual_eq,wallKernel,centered_stretch,centered_stretch,
    W.sector_scale (G.gap _) hu hv hr hs,point_lens,point_lens]

end Beam

end Polygon.Transfer.NormalForm.Sectors
