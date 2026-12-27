import Polygon.OrbitWordParamConeRadialBeam

/-! # A pulse with either endpoint stretched has the same varying-radius convention -/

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

lemma stretch_one (z : space N) (x : Plane) : L.stretch z 1 x = x := by
  rw [stretch,one_smul]
  abel

lemma actual_left (G : Tail.Fan.NormalData K z)
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) {r : ℝ} (hr : 0 < r) (h p t : ℝ) :
    L.actual W z (L.stretch z r x) y h p t =
      W.radialPair (Tail.Fan.delta z L.edge) (azimuth (centerFrame z L.edge x))
        (azimuth (centerFrame z L.edge y)) (r*dist x (point (L.edge+1) z))
        (dist y (point (L.edge+1) z)) h p t := by
  simpa only [stretch_one,one_mul] using L.actual_radial W G hx hy hr zero_lt_one h p t

lemma actual_right (G : Tail.Fan.NormalData K z)
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) {r : ℝ} (hr : 0 < r) (h p t : ℝ) :
    L.actual W z x (L.stretch z r y) h p t =
      W.radialPair (Tail.Fan.delta z L.edge) (azimuth (centerFrame z L.edge x))
        (azimuth (centerFrame z L.edge y)) (r*dist y (point (L.edge+1) z))
        (dist x (point (L.edge+1) z)) h p t := by
  have he := L.actual_radial W G hx hy zero_lt_one hr h p t
  rw [stretch_one,one_mul] at he
  rw [he,←(Radial.paired_response W (G.gap _) _ _ _ _ _ _ _).2,
    ←(Radial.paired_response W (G.gap _) _ _ _ _ _ _ _).2]
  apply integral_congr_ae
  filter_upwards with v
  rw [Radial.response,Radial.response,Radial.chord_flip]

end Beam

end Polygon.Transfer.NormalForm.Sectors
