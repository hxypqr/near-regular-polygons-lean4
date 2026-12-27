import Polygon.OrbitWordParamConeJetPacketTrim

/-! # Uniform L¹ and L² tail estimates in physical spatial coordinates -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


namespace Moving

lemma state_difference (hh : 0 < h) (a b : Plane → ℂ) (y ξ u : Plane) :
    ‖state a h y ξ (y+√h • u) - state b h y ξ (y+√h • u)‖ =
      (√h)⁻¹ * ‖a u-b u‖ := by
  rw [state,state,←mul_sub,add_sub_cancel_left,inv_smul_smul₀ (sqrt_pos.mpr hh).ne',
    norm_mul,norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

private lemma move_integral (hh : 0 < h) (y : Plane) (F : Plane → ℝ) :
    (∫ p, F p) = h * ∫ u : Plane, F (y+√h • u) := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun p => F (y+p)) (√h)
    (hR:=sqrt_nonneg _),integral_add_left_eq_self]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,Real.sq_sqrt hh.le]
  rw [smul_eq_mul,mul_inv_cancel_left₀ hh.ne']

theorem state_trim_l1 (ha : PacketJets a m h d k M) (hm : 0 ≤ M)
    (hh : 0 < h) (hu : h ≤ 1) (hq : q ≤ reserve m*k) (y ξ : Plane) :
    (∫ p, ‖state a h y ξ p - state (trimmed a m h) h y ξ p‖) ≤
    √h * (M*h^q) * ∫ u, weight u := by
  rw [move_integral hh y]
  simp_rw [state_difference hh]
  rw [integral_const_mul,←mul_assoc,show h*(√h)⁻¹ = √h by
    rw [← div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr hh).ne',Real.mul_self_sqrt hh.le],
    mul_assoc,←integral_const_mul (M*h^q)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (weight_int.const_mul _) (Eventually.of_forall (ha.trim_loss hm hh hu hq))

theorem state_trim_l2 (ha : PacketJets a m h d k M) (hm : 0 ≤ M)
    (hh : 0 < h) (hu : h ≤ 1) (hq : q ≤ reserve m*k) (y ξ : Plane) :
    (∫ p, ‖state a h y ξ p - state (trimmed a m h) h y ξ p‖^2) ≤
    (M*h^q)^2 * ∫ u, weight u := by
  rw [move_integral hh y]
  simp_rw [state_difference hh,mul_pow,inv_pow,Real.sq_sqrt hh.le]
  rw [integral_const_mul,mul_inv_cancel_left₀ hh.ne',←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
    (weight_int.const_mul _)
  filter_upwards with u
  refine (pow_le_pow_left₀ (norm_nonneg _) (ha.trim_loss hm hh hu hq u) 2).trans ?_
  rw [mul_pow]
  have hl : weight u ≤ 1 := by
    rw [weight,Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by simp) (by norm_num))
  rw [← mul_pow M (h^q)]
  exact mul_le_mul_of_nonneg_left (show weight u ^ 2 ≤ weight u by rw [sq];exact mul_le_of_le_one_left (weight_nonneg u) hl) (sq_nonneg _)

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
