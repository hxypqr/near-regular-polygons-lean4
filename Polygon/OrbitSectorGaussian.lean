import Polygon.OrbitSectorIdentify

/-! # Scalar propagation instead of the sector heat kernel series -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

/-- Test heat propagation at time 1/2 on the separated Gaussian data
r^ν sin (ν θ) exp (-(k+1) r²). The Jacobian in (radius², normalized angle)
coordinates is (π-δ)/2. -/
def GaussianModes : Prop := ∀ δ ∈ Ioo 0 π, ∀ u > 0, ∀ n : ℕ, ∀ a ∈ Ioo (0:ℝ) 1, ∀ k : ℕ,
  let ν := Angle.order (Angles.ratio δ) n
  (π-δ)/2 * (∫ v in Ioi (0:ℝ), weighted ν (k+1) (component δ n u a) v) =
    evolved ν (sqrt u) (basisFun n a) (k+1)

theorem GaussianModes.off_diagonal (h : GaussianModes)
    {δ u a v : ℝ} (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (n : ℕ) (ha : a ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) :
    component δ n u a v =
      profile (Angle.order (Angles.ratio δ) n) (sqrt u) (basisFun n a / (π-δ)) v := by
  have hp := sub_pos.mpr hd.2
  have hν := Angle.order_one (Angle.ratio_one hd) n
  apply identify hν (sqrt_nonneg _) hv (component_cont hd n u a hv)
    (fun _ hβ => weighted_int hd n u a hν hβ)
  intro k
  have he := h δ hd u hu n a ha k
  dsimp only [evolved] at he ⊢
  apply mul_left_cancel₀ (show (π-δ)/2 ≠ 0 by positivity)
  rw [he]
  field_simp

lemma basis_sq (n : ℕ) : (∫ a, basisFun n a * basisFun n a ∂unit) = 1 := by
  simp_rw [basisFun,mul_mul_mul_comm (sqrt 2) _ (sqrt 2)]
  rw [integral_const_mul,mul_self_sqrt (by norm_num),
    Square.Sine.orthogonal (Nat.succ_pos n) (Nat.succ_pos n)]
  norm_num

theorem GaussianModes.radial (h : GaussianModes) : RadialMoments := by
  intro δ hd
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) n
  conv_rhs => rw [← one_mul (exp _ / _ * _),← basis_sq n]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  change basisFun n a * component δ n u a u = _
  rw [h.off_diagonal hd hu n ha hu,profile,sq_sqrt hu.le,mul_self_sqrt hu.le,
    show -(u+u)/2 = -u by ring]
  ring

theorem GaussianModes.expansion (h : GaussianModes) : Angle.AngularExpansion := h.radial.expansion

theorem GaussianModes.classical (h : GaussianModes) : ClassicalPolygon := h.expansion.classical

end CornerRate.Sector
end Polygon
