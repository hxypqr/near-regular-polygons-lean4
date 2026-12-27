import Polygon.OrbitRoutePacketPhase

/-! # A regular expression for the second-order radial phase at zero scale -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Transfer.Ray Shear.Billiard.Angular
variable {v u : Plane} {t : ℝ}

def radialSlope (v u : Plane) := inner ℝ (unitDir v) u

def radialDen (v : Plane) (t : ℝ) (u : Plane) :=
  ‖v + t • u‖ + (‖v‖ + t * radialSlope v u)

def bend (v : Plane) (t : ℝ) (u : Plane) :=
  (‖u‖^2 - (radialSlope v u)^2) / radialDen v t u

lemma slope_mul (hv : v ≠ 0) (u : Plane) :
    ‖v‖ * radialSlope v u = inner ℝ v u := by
  rw [radialSlope,unitDir,real_inner_smul_left,←mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]

lemma slope_le (hv : v ≠ 0) (u : Plane) : |radialSlope v u| ≤ ‖u‖ := by
  have hs : ‖unitDir v‖ = 1 := by
    rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hs,one_mul])

lemma radial_regular (h : |t| * ‖u‖ < ‖v‖) :
    v ≠ 0 ∧ v+t • u ≠ 0 ∧ 0 < radialDen v t u := by
  have hv := norm_pos_iff.mp ((show 0 ≤ |t| * ‖u‖ by positivity).trans_lt h)
  have he : ‖t • u‖ < ‖v‖ := by rwa [norm_smul,Real.norm_eq_abs]
  have hn : v+t • u ≠ 0 := by
    intro hz
    exact he.ne (by rw [eq_neg_of_add_eq_zero_right hz,norm_neg])
  refine ⟨hv,hn,add_pos (norm_pos_iff.mpr hn) ?_⟩
  have ht := mul_le_mul_of_nonneg_left (slope_le hv u) (abs_nonneg t)
  rw [←abs_mul] at ht
  linarith [neg_le_abs (t * radialSlope v u)]

theorem radial_split (h : |t| * ‖u‖ < ‖v‖) :
    ‖v + t • u‖ = ‖v‖ + t * radialSlope v u + t^2 * bend v t u := by
  obtain ⟨hv,_,hd⟩ := radial_regular h
  rw [← sub_eq_iff_eq_add',bend,←mul_div_assoc,eq_div_iff hd.ne',radialDen,mul_comm,←sq_sub_sq,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ←slope_mul hv]
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent
