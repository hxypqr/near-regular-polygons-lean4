import Polygon.CapacityBessel

/-! Uniqueness of the bounded regular radial mode by the maximum
principle. At any interior maximum of a difference with positive
value, the Bessel equation forces a strictly positive second derivative. -/

noncomputable section
namespace Polygon.Capacity.Bessel
open Filter Set Topology

structure Radial (a τ : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Icc 0 1)
  tip : f 0 = 0
  diff : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f x
  flux : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun r => r * deriv f r)
    ((a^2 - τ*x^2) * f x / x) x

namespace Radial
variable {a τ : ℝ} {f g : ℝ → ℝ}

lemma sub (hf : Radial a τ f) (hg : Radial a τ g) :
    Radial a τ (fun t => f t - g t) := by
  refine ⟨hf.continuous.sub hg.continuous, by rw [hf.tip,hg.tip,sub_self],
    fun x hx => (hf.diff x hx).sub (hg.diff x hx),?_⟩
  intro x hx
  rw [mul_sub,sub_div]
  apply ((hf.flux x hx).sub (hg.flux x hx)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [deriv_fun_sub (hf.diff y hy) (hg.diff y hy),mul_sub]
  rfl

lemma scale (hf : Radial a τ f) (c : ℝ) : Radial a τ (fun t => c * f t) := by
  refine ⟨continuousOn_const.mul hf.continuous, by rw [hf.tip,mul_zero],
    fun x hx => (hf.diff x hx).const_mul _,?_⟩
  intro x hx
  rw [mul_left_comm _ c, mul_div_assoc]
  apply ((hf.flux x hx).const_mul c).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [deriv_const_mul c (hf.diff y hy),mul_left_comm]

lemma nonpos (ha : 1 ≤ a) (hτ : τ ≤ 1) (hf : Radial a τ f)
    (h₁ : f 1 ≤ 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ 0 := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.continuous
  apply (hm ht).trans
  by_contra! h
  have hx₀ : 0 < x := hx.1.lt_of_ne (by rintro rfl; rw [hf.tip] at h; exact lt_irrefl _ h)
  have hx₁ : x < 1 := hx.2.lt_of_ne (by rintro rfl; exact h.not_ge h₁)
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx₀,hx₁⟩
  have hmax := hm.isLocalMax (Icc_mem_nhds hx₀ hx₁)
  have hd := hmax.deriv_eq_zero
  have hp : 0 < a^2 - τ*x^2 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) hτ]
  have h₂ : 0 < deriv (deriv f) x := by
    have hh := (hf.flux x hi).div (hasDerivAt_id' x) hx₀.ne'
    have he : deriv f =ᶠ[𝓝 x] fun y => y * deriv f y / y := by
      filter_upwards [eventually_ne_nhds hx₀.ne'] with y hy
      exact (mul_div_cancel_left₀ _ hy).symm
    rw [(hh.congr_of_eventuallyEq he).deriv,hd]
    simp only [mul_zero,zero_mul,sub_zero]
    positivity
  have hmin := isLocalMin_of_deriv_deriv_pos h₂ hd (hf.diff x hi).continuousAt
  have hc : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax,hmin] with y hy hy'
    exact le_antisymm hy hy'
  rw [hc.deriv.deriv_eq, deriv_const', deriv_const'] at h₂
  exact lt_irrefl _ h₂

theorem unique (ha : 1 ≤ a) (hτ : τ ≤ 1) (hf : Radial a τ f) (hg : Radial a τ g)
    (h₁ : f 1 = g 1) : EqOn f g (Icc (0:ℝ) 1) := by
  intro t ht
  exact le_antisymm
    (sub_nonpos.mp (nonpos ha hτ (hf.sub hg) (sub_nonpos.mpr h₁.le) t ht))
    (sub_nonpos.mp (nonpos ha hτ (hg.sub hf) (sub_nonpos.mpr h₁.ge) t ht))

end Radial
end Polygon.Capacity.Bessel
