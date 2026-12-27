import Polygon.CapacityBesselEquation
import Polygon.CapacityBesselUnique

/-! The Bessel factor selected by the value at the outer radius.
The physical radial variable is the fraction of the sector radius. -/
noncomputable section
namespace Polygon.Capacity.Bessel
open Filter Set Topology Real

def profile (a τ x : ℝ) := x^a * F a (τ * x^2)

variable {a τ x : ℝ}

private lemma size (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ τ*x^2 ∧ τ*x^2 ≤ 1 :=
  ⟨by positivity, mul_le_one₀ h₁ (sq_nonneg x) (pow_le_one₀ hx.1 hx.2)⟩

private lemma power_deriv (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun y => y^a) (x^a * a / x) x := by
  convert (hasDerivAt_id' x).rpow_const (p := a) (Or.inl hx.ne') using 1
  rw [show x^a = x^(a-1) * x by rw [← rpow_add_one hx.ne',sub_add_cancel]]
  field_simp

private lemma profile_deriv (ha : 1 ≤ a) (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (profile a τ)
      (x^a * (a * F a (τ*x^2) + 2*(τ*x^2) * dF a (τ*x^2)) / x) x := by
  obtain ⟨hp,hq⟩ := size h₀ h₁ (Ioo_subset_Icc_self hx)
  have hs := (hasDerivAt_pow 2 x).const_mul τ
  have hd := (derivative ha hp hq).1.comp x hs
  have h := (power_deriv hx.1 a).mul hd
  have hxp := hx.1.ne'
  convert! h using 1
  simp only [Function.comp_apply,Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

theorem profile_radial (ha : 1 ≤ a) (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) :
    Radial a τ (profile a τ) := by
  refine ⟨?_,?_,fun _ hx => (profile_deriv ha h₀ h₁ hx).differentiableAt,?_⟩
  · have h : Continuous (fun x : ℝ => x^a) :=
      continuous_id.rpow_const (fun _ => Or.inr (zero_le_one.trans ha))
    intro x hx
    obtain ⟨hp,hq⟩ := size h₀ h₁ hx
    have hh := ((derivative ha hp hq).1.comp x ((hasDerivAt_pow 2 x).const_mul τ)).continuousAt
    exact (h.continuousAt.mul hh).continuousWithinAt
  · rw [profile, zero_rpow (zero_lt_one.trans_le ha).ne',zero_mul]
  · intro x hx
    obtain ⟨hp,hq⟩ := size h₀ h₁ (Ioo_subset_Icc_self hx)
    have hs := (hasDerivAt_pow 2 x).const_mul τ
    have hd := (derivative ha hp hq).1.comp x hs
    obtain ⟨hh,he⟩ := derivative_dF ha hp hq
    have hu := (power_deriv hx.1 a).mul ((hd.const_mul a).add
      ((hs.const_mul 2).mul (hh.comp x hs)))
    have heq : (fun r => r * deriv (profile a τ) r) =ᶠ[𝓝 x]
        fun y => y^a * (a * F a (τ*y^2) + 2*(τ*y^2) * dF a (τ*y^2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [(profile_deriv ha h₀ h₁ hy).deriv,mul_div_cancel₀ _ hy.1.ne']
    have hxp := hx.1.ne'
    convert! hu.congr_of_eventuallyEq heq using 1
    simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,profile]
    field_simp
    linear_combination -(x^a*τ*x^2) * he

theorem radial_formula {f : ℝ → ℝ} (ha : 1 ≤ a) (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1)
    (hf : Radial a τ f) (hx : x ∈ Icc (0:ℝ) 1) :
    f x = f 1 / F a τ * profile a τ x := by
  apply Radial.unique ha h₁ hf ((profile_radial ha h₀ h₁).scale (f 1 / F a τ)) _ hx
  have hh : 0 < F a τ := (by norm_num : (0:ℝ) < 2/3).trans_le (range_bound ha h₀ h₁).1
  rw [profile,Real.one_rpow,one_mul,one_pow,mul_one,div_mul_cancel₀ _ hh.ne']

end Polygon.Capacity.Bessel
