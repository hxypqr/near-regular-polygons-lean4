import Polygon.OrbitHexWaveSommerfeldMaskRadial
import Polygon.OrbitSpatialCoherentRadial

/-! The angularly rejected physical packet in the radial Fourier normalization. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body} {h : ℝ}
    (G : Profile) (c ξ : Plane)

theorem radial_pair (hh : 0 < h) (hs : A.Smooth)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    (q : Plane) (κ : ℝ) (f : Plane → ℂ) :
    (∫ p, f p * Hexagon.Packet.phase (κ*dist p q/h) *
      reject (A.m j) u ((G.dilate hh).scaled h c ξ) p) =
    (↑(√h) : ℂ) * Hexagon.Packet.phase (⟪ξ,c⟫_ℝ/h) *
      radialIntegral (c-q) ξ (√h) κ
        (fun y => f (c+√h • y) * conj (G.envelope c h (A.m j) u y)) := by
  rw [G.radial_packet c ξ hh hs H j q κ f,radialIntegral]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  dsimp only
  rw [Shear.Billiard.Angular.phase,dist_eq_norm,add_sub_cancel_left,
    add_sub_right_comm,Real.sq_sqrt hh.le]
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent.Profile

