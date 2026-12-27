import Polygon.OrbitWordParamConeJetPacketSymbol
import Polygon.OrbitHexWaveSommerfeldMovingCarrier

/-! # Exact radial formula for a translated physical carrier -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


namespace Moving

def dephase (o : Plane) (h κ : ℝ) (f : Plane → ℂ) (p : Plane) :=
  (phase (κ*dist p o/h))⁻¹ * f p

lemma state_phase (hh : 0 < h) (ξ p : Plane) :
    phase (2*π*⟪p,carrier h ξ⟫_ℝ) = phase (⟪ξ,p⟫_ℝ/h) := by
  rw [carrier,real_inner_smul_right,real_inner_comm]
  congr 1
  field_simp

theorem state_radial (hh : 0 < h) (ξ y o : Plane) (κ : ℝ)
    (a f : Plane → ℂ) :
    (∫ p, f p * state a h y ξ p) =
      (↑(√h) : ℂ)*phase (⟪ξ,y⟫_ℝ/h) *
      radialIntegral (y-o) ξ (√h) κ (fun u => dephase o h κ f (y+√h • u) * a u) := by
  let F := fun p => f p * state a h y ξ p
  have he : (∫ p, F p) = (h:ℂ) * ∫ u : Plane, F (y+√h • u) := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun p => F (y+p)) (√h)
      (hR:=sqrt_nonneg _),integral_add_left_eq_self]
    simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,Real.sq_sqrt hh.le]
    rw [←Complex.real_smul,smul_inv_smul₀ hh.ne']
  refine he.trans ?_
  rw [radialIntegral,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [F,state,dephase]
  rw [state_phase hh,add_sub_cancel_left,inv_smul_smul₀ (sqrt_pos.mpr hh).ne',
    Real.sq_sqrt hh.le,inner_add_right,add_div,add_div,phase_add,phase_add,
    show y-o+√h • u = y+√h • u-o by abel,←dist_eq_norm]
  have hs : (h:ℂ)*↑((√h)⁻¹) = ↑(√h) := by
    rw [←Complex.ofReal_mul,←div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr hh).ne' |>.mpr
      (show h = √h * √h by rw [Real.mul_self_sqrt hh.le])]
  have hp : phase (κ*dist (y+√h • u) o/h) *
      (phase (κ*dist (y+√h • u) o/h))⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
  linear_combination (f (y+√h • u) * phase (⟪ξ,y⟫_ℝ/h) *
    phase (⟪ξ,√h • u⟫_ℝ/h) * a u) * hs -
    (↑(√h) * f (y+√h • u) * phase (⟪ξ,y⟫_ℝ/h) *
      phase (⟪ξ,√h • u⟫_ℝ/h) * a u) * hp

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
