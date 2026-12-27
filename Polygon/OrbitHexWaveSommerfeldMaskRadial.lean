import Polygon.OrbitHexWaveSommerfeldMaskEnvelope
import Polygon.OrbitRoutePacketPhase

/-! The packet pairing against an arbitrary radial phase, on the
unit-scale variables used for differentiating the envelope. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body} {h : ℝ}
    (G : Profile) (c ξ : Plane)

private lemma dilation (hh : 0 < h) (F : Plane → ℂ) :
    (∫ p, F p) = (h:ℂ) * ∫ y : Plane, F (c+√h • y) := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun p => F (c+p)) (√h)
    (hR:=sqrt_nonneg _),integral_add_left_eq_self]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,Real.sq_sqrt hh.le]
  rw [← Complex.real_smul,smul_inv_smul₀ hh.ne']

private lemma carrier (hh : 0 < h) (p : Plane) :
    conj ((Real.fourierChar (-⟪p,(2*π*h)⁻¹ • ξ⟫_ℝ)) : ℂ) =
      Hexagon.Packet.phase (⟪ξ,p⟫_ℝ/h) := by
  rw [Real.fourierChar_apply,←Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,←neg_mul,←Complex.ofReal_neg,real_inner_smul_right,
    real_inner_comm,Hexagon.Packet.phase]
  have he : -(2 * π * -((2 * π * h)⁻¹ * ⟪ξ,p⟫_ℝ)) = ⟪ξ,p⟫_ℝ / h := by
    field_simp
  rw [he]

theorem radial_packet (hh : 0 < h) (hs : A.Smooth)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    (q : Plane) (κ : ℝ) (f : Plane → ℂ) :
    (∫ p, f p * Hexagon.Packet.phase (κ*dist p q/h) *
      reject (A.m j) u ((G.dilate hh).scaled h c ξ) p) =
    (↑(√h) : ℂ) * Hexagon.Packet.phase (⟪ξ,c⟫_ℝ/h) *
      ∫ y : Plane,
        let p := c+√h • y
        f p * Hexagon.Packet.phase (Shear.Billiard.Angular.phase c ξ q κ p / h) *
          conj (G.envelope c h (A.m j) u y) := by
  let w := fun p : Plane => f p * Hexagon.Packet.phase (κ*dist p q/h) *
    conj ((Real.fourierChar (-⟪p,(2*π*h)⁻¹ • ξ⟫_ℝ) : ℂ) *
      ↑((√h)⁻¹) * G.envelope c h (A.m j) u ((√h)⁻¹ • (p-c)))
  refine Eq.trans (b:=∫ p, w p) (integral_congr_ae ?_) ?_
  · filter_upwards [G.envelope_packet c ξ hh hs H j] with p hp
    dsimp only [w]
    rw [hp]
  rw [dilation c hh w,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [w]
  rw [add_sub_cancel_left,inv_smul_smul₀ (sqrt_pos.mpr hh).ne',
    map_mul,map_mul,Complex.conj_ofReal,carrier ξ hh]
  have hphase (p : Plane) :
      Hexagon.Packet.phase (κ*dist p q/h) * Hexagon.Packet.phase (⟪ξ,p⟫_ℝ/h) =
      Hexagon.Packet.phase (⟪ξ,c⟫_ℝ/h) *
        Hexagon.Packet.phase (Shear.Billiard.Angular.phase c ξ q κ p/h) := by
    rw [←phase_add,←phase_add,Shear.Billiard.Angular.phase,inner_sub_right]
    congr 1
    ring
  have hs' : (h:ℂ)*↑((√h)⁻¹) = ↑(√h) := by
    rw [←Complex.ofReal_mul,←div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr hh).ne' |>.mpr
      (show h = √h * √h by rw [Real.mul_self_sqrt hh.le])]
  let p := c+√h • y
  calc
    _ = ((h:ℂ)*↑((√h)⁻¹)) *
        (Hexagon.Packet.phase (κ*dist p q/h) * Hexagon.Packet.phase (⟪ξ,p⟫_ℝ/h)) *
        (f p * conj (G.envelope c h (A.m j) u y)) := by dsimp only [p]; ring
    _ = _ := by rw [hs',hphase]; dsimp only [p]; ring

end Polygon.Transfer.NormalForm.Sectors.Coherent.Profile

