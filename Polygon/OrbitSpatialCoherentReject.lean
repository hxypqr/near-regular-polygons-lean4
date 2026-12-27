import Polygon.OrbitSpatialCoherentFar
import Polygon.OrbitHexWaveSommerfeldMaskPairs

/-! # The rejected part of a partition cannot see a distant packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail CutOrder ContinuousLinearMap
variable {N : ℕ} {A : Layout N} {R : ℝ}

theorem far_reject (G : Profile) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (he : Enclosed A R)
    {x : Plane} (hx : R+1 < ‖x‖) (ξ : Plane) (i : Fin A.count) (v : FilterMask) :
    reject (A.m i) v ((G.dilate hh).scaled h x ξ) = 0 := by
  let g := (G.dilate hh).scaled h x ξ
  let F := (A.m i).multiplier
  let P := (A.supportMask i).multiplier
  have ha : F * P = F := A.absorb_support i
  have hz (u : FilterMask) : F (u.multiplier g) = 0 := by
    rw [←ha]
    change F (P (u.multiplier g)) = 0
    rw [show P (u.multiplier g) = 0 from far_packet G hg hh hu he hx ξ i u,map_zero]
  have ht : F g = 0 := by
    rw [←ha]
    exact hz (A.supportMask i)
  change F (g - v.multiplier g) = 0
  rw [map_sub,ht,hz,sub_zero]

end Polygon.Transfer.NormalForm.Sectors.Coherent
