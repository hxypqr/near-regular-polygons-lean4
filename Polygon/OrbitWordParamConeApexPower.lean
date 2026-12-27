import Polygon.OrbitWordParamConeApexDensity

/-! # Factoring the angular power at vanishing radial product -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front

namespace Apex
variable {τ E k : ℝ}

def base (τ E : ℝ) := τ+E+√((τ+E)^2-τ^2)
def term (x y θ : ℝ) := 2*x*y*sin θ / (x^2+y^2-2*x*y*cos θ)

lemma base_gt (τ : ℝ) (hE : 0 < E) : τ < base τ E := by
  unfold base
  linarith [sqrt_nonneg ((τ+E)^2-τ^2)]

lemma scaled (ht : 0 < τ) (hE : 0 < E) :
    arcosh (1+E/τ) = log (base τ E / τ) := by
  have hD : 0 < (τ+E)^2-τ^2 := by nlinarith
  rw [arcosh,show (1+E/τ)^2-1 = ((τ+E)^2-τ^2)/τ^2 by field_simp,
    sqrt_div hD.le,sqrt_sq ht.le,base]
  congr 1
  field_simp

lemma power (ht : 0 < τ) (hE : 0 < E) (k : ℝ) :
    exp (arcosh (1+E/τ)/k) = base τ E ^ k⁻¹ / τ ^ k⁻¹ := by
  have hd := ht.trans (base_gt τ hE)
  rw [← div_rpow hd.le ht.le,rpow_def_of_pos (div_pos hd ht),scaled ht hE,div_eq_mul_inv]

lemma term_eq (ht : 0 < τ) (hE : 0 < E) (k θ : ℝ) :
    sin θ / (cosh (arcosh (1+E/τ)/k)-cos θ) = term (τ^k⁻¹) (base τ E^k⁻¹) θ := by
  rw [cosh_eq,exp_neg,power ht hE,inv_div,term]
  have hd := ht.trans (base_gt τ hE)
  have h₁ := rpow_pos_of_pos ht k⁻¹
  have h₂ := rpow_pos_of_pos hd k⁻¹
  rw [show (base τ E ^ k⁻¹ / τ ^ k⁻¹ + τ ^ k⁻¹ / base τ E ^ k⁻¹) / 2 - cos θ =
      ((τ ^ k⁻¹)^2 + (base τ E ^ k⁻¹)^2 - 2 * (τ ^ k⁻¹) * (base τ E ^ k⁻¹) * cos θ) /
      (2 * (τ ^ k⁻¹) * (base τ E ^ k⁻¹)) by field_simp;ring,div_div_eq_mul_div,mul_comm]

def radial (u : Angle) (τ E X : ℝ) :=
  let Y := base τ E ^ (κ u)⁻¹
  (-2) * ((term X Y (A u + B u) + term X Y (A u - B u)) / √(2*τ+E)) / (4*π^2*κ u*√2)

lemma radial_eq (ht : 0 < τ) (hE : 0 < E) (u : Angle) :
    (√τ)⁻¹ * kernel u (E/τ) = radial u τ E (τ ^ (κ u)⁻¹) := by
  unfold kernel angularFactor radial
  simp only [term_eq ht hE]
  rw [show 2+E/τ = (2*τ+E)/τ by field_simp,sqrt_div (by positivity)]
  have h := sqrt_pos.mpr ht
  field_simp

lemma term_pos {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) (θ : ℝ) :
    0 < x^2+y^2-2*x*y*cos θ := by
  have hl := mul_le_mul_of_nonneg_left (cos_le_one θ) (show 0 ≤ 2*x*y by
    have := hx.trans hy.le; positivity)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hy)]

end Apex


end Polygon.Transfer.NormalForm.Cone
