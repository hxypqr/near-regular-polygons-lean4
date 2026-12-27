import Polygon.OrbitAngleDistance
import Polygon.OrbitAngleSum

/-! # Angular separation suffices for the classical polygon coefficient

For a sector of opening π−δ the Dirichlet angular orders are kπ/(π−δ),
k = 1, 2, ... . The input is only the angular average of the bridge
survival probabilities at a fixed squared radius u. The integration
in radius, the singular subtractions, and the conversion to polygonal
heat coefficients are all proved here.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

/-- The angularly integrated Sommerfeld expansion at unit bridge time.
The modified Bessel functions are defined by their Poisson integrals. -/
def AngularExpansion : Prop := ∀ δ ∈ Ioo 0 π, ∀ᵐ u ∂ray,
  angular δ u = 2*π * exp (-u) * ∑' n : ℕ, bessel (order (Angles.ratio δ) n) u

lemma ratio_one {δ : ℝ} (hd : δ ∈ Ioo 0 π) : 1 ≤ Angles.ratio δ := by
  rw [Angles.ratio,show 1-δ/π = (π-δ)/π by field_simp,inv_div]
  exact (one_le_div (sub_pos.mpr hd.2)).mpr (by linarith [hd.1])

theorem AngularExpansion.sector (h : AngularExpansion) : SectorTrace := by
  intro δ hd t ht
  rw [polar_transform hd ht]
  have he := angular_integral (ratio_one hd) ht
  calc
    _ = ∫ u in Ioi (0:ℝ), sin δ*π *
          ∑' n : ℕ, damped (order (Angles.ratio δ) n) t u := by
      apply integral_congr_ae
      filter_upwards [h δ hd] with u hu
      simp only [damped,tsum_mul_left,hu]
      rw [show -(cosh (2*t)*u) = -(eps t*u)+(-u) by rw [eps_identity]; ring,exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul,he]
      ring

theorem AngularExpansion.classical (h : AngularExpansion) : ClassicalPolygon := h.sector.classical

end CornerRate.Angle
end Polygon
