import Polygon.OrbitHexWaveRegionMoment
import Polygon.OrbitHexWaveRegionAverage

/-! Injectivity of Gaussian averaging on bounded even continuous
ambient L²-valued signals. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Weierstrass
open Real Filter Topology MeasureTheory Set
open scoped InnerProductSpace

variable {f : ℝ → Ambient} {B a : ℝ}

lemma weighted_integrable (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B)
    (ha : 0 < a) : Integrable (fun t => exp (-a*t^2) • f t) := by
  have he : Continuous (fun t => exp (-a*t^2) • f t) := by fun_prop
  refine ((integrable_exp_neg_mul_sq ha).mul_const B).mono' he.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le

lemma coeff_weight (f : ℝ → Ambient) (a t : ℝ) :
    coeff a t • f t = ((1/2:ℂ) * (Z a:ℂ)⁻¹) • (exp (-b a*t^2) • f t) := by
  rw [coeff,weight,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul,mul_assoc]
  rfl

lemma signal_integrable (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B)
    (ha : 0 < a) : Integrable (fun t => coeff a t • f t) := by
  simp_rw [coeff_weight]
  exact (weighted_integrable hc hb (b_pos ha)).smul ((1/2:ℂ) * (Z a:ℂ)⁻¹)

lemma moments_zero (f : ℝ → Ambient)
    (hm : ∀ a : ℝ, 0 < a → (∫ t, coeff a t • f t) = 0) (a : ℝ) (ha : 0 < a) :
    (∫ t, exp (-a*t^2) • f t) = 0 := by
  let u := 1/(4*a)
  have hu : 0 < u := by unfold u;positivity
  have he : b u = a := by unfold b u;field_simp
  have hz : (Z u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sqrt_pos_of_pos (div_pos pi_pos (b_pos hu))).ne'
  have h := hm u hu
  simp_rw [coeff_weight,he] at h
  rw [integral_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (inv_ne_zero hz))

theorem vector_unique (hc : Continuous f) (he : ∀ t, f |t| = f t) (hb : ∀ t, ‖f t‖ ≤ B)
    (hm : ∀ a : ℝ, 0 < a → (∫ t, coeff a t • f t) = 0) (t : ℝ) :
    f t = 0 := by
  let L : Ambient →L[ℝ] ℝ := innerSL ℝ (f t)
  have h₁ : Integrable (fun s => exp (-s^2) * L (f s)) := by
    have h := L.integrable_comp (weighted_integrable hc hb (show (0:ℝ) < 1 by norm_num))
    simpa only [Function.comp_apply,map_smul,smul_eq_mul,neg_one_mul] using h
  have h₂ (k : ℕ) : (∫ s, exp (-((k:ℝ)+1)*s^2) * L (f s)) = 0 := by
    have hp : 0 < (k:ℝ)+1 := by positivity
    have h := L.integral_comp_comm (weighted_integrable hc hb hp)
    rw [moments_zero f hm _ hp,map_zero] at h
    simpa only [Function.comp_apply,map_smul,smul_eq_mul] using h
  have hz := gaussian_unique (fun s => L (f s)) (L.continuous.comp hc)
    (fun s => congrArg L (he s)) h₁ h₂ t
  exact inner_self_eq_zero.mp (show ⟪f t,f t⟫_ℝ = 0 from hz)

theorem same_signal {g : ℝ → Ambient} {C : ℝ}
    (hc : Continuous f) (he : ∀ t, f |t| = f t) (hb : ∀ t, ‖f t‖ ≤ B)
    (gc : Continuous g) (ge : ∀ t, g |t| = g t) (gb : ∀ t, ‖g t‖ ≤ C)
    (hm : ∀ a : ℝ, 0 < a → (∫ t, coeff a t • f t) = ∫ t, coeff a t • g t) : f = g := by
  funext t
  apply sub_eq_zero.mp
  refine vector_unique (B := B+C) (f := fun t => f t - g t) (hc.sub gc)
    (fun s => by rw [he,ge]) (fun s => (norm_sub_le _ _).trans (add_le_add (hb s) (gb s))) ?_ t
  intro a ha
  simp_rw [smul_sub]
  rw [integral_sub (signal_integrable hc hb ha) (signal_integrable gc gb ha),hm a ha,sub_self]

end Polygon.Hexagon.Packet.Spectral.Weierstrass
