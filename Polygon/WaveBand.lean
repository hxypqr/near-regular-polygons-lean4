import Mathlib

/-! The real phase projection of the leading diffractive profile.  The weight
includes the factor `ρ^(-r/2)`. Its support lies in the positive frequencies. -/
noncomputable section
namespace Polygon.Wave
open MeasureTheory Filter Real
open scoped ContDiff Topology

structure Band where
  weight : ℝ → ℝ
  continuous : Continuous weight
  compact : HasCompactSupport weight
  nonneg : ∀ ρ, 0 ≤ weight ρ
  positive_freq : ∀ ρ, weight ρ ≠ 0 → 0 < ρ
  nonzero : ∃ ρ, weight ρ ≠ 0

namespace Band
variable (b : Band)

def kernel (d j : ℕ) (t ρ : ℝ) : ℝ :=
  b.weight ρ * ρ^j * cos (ρ*t + j*(π/2) - d*(π/2))

def profile (d j : ℕ) (t : ℝ) := ∫ ρ, b.kernel d j t ρ

lemma kernel_continuous (d j : ℕ) (t : ℝ) : Continuous (b.kernel d j t) := by
  unfold kernel
  have hw := b.continuous
  fun_prop

lemma kernel_derivative (d j : ℕ) (t ρ : ℝ) :
    HasDerivAt (fun s => b.kernel d j s ρ) (b.kernel d (j+1) t ρ) t := by
  have h := ((((hasDerivAt_id' t).const_mul ρ).add_const
    ((j:ℝ)*(π/2))).sub_const ((d:ℝ)*(π/2))).cos.const_mul (b.weight ρ * ρ^j)
  unfold kernel
  rw [show ρ*t+↑(j+1:ℕ)*(π/2)-(d:ℝ)*(π/2) =
    (ρ*t+j*(π/2)-d*(π/2))+π/2 by push_cast; ring, cos_add_pi_div_two]
  have he (z : ℝ) : b.weight ρ * ρ^(j+1) * -sin z =
      b.weight ρ * ρ^j * (-sin z * (ρ*1)) := by ring
  rw [he]
  exact h

lemma kernel_integrable (d j : ℕ) (t : ℝ) : Integrable (b.kernel d j t) := by
  apply (b.kernel_continuous d j t).integrable_of_hasCompactSupport
  exact (b.compact.mul_right (f' := fun ρ => ρ^j)).mul_right
    (f' := fun ρ => cos (ρ*t+j*(π/2)-d*(π/2)))

lemma profile_derivative (d j : ℕ) (t : ℝ) :
    HasDerivAt (b.profile d j) (b.profile d (j+1) t) t := by
  have hi : Integrable (fun ρ => b.weight ρ * ρ^(j+1)) := by
    apply (b.continuous.mul (continuous_id.pow _)).integrable_of_hasCompactSupport
    exact b.compact.mul_right
  have hbound : ∀ᵐ (ρ : ℝ), ∀ x ∈ Set.univ,
      ‖b.kernel d (j+1) x ρ‖ ≤ ‖b.weight ρ * ρ^(j+1)‖ := by
    refine Filter.Eventually.of_forall (fun ρ x _ => ?_)
    rw [kernel, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := b.kernel d j) (F' := b.kernel d (j+1)) (x₀ := t) (Filter.univ_mem)
    (Filter.Eventually.of_forall fun u => (b.kernel_integrable d j u).aestronglyMeasurable)
    (b.kernel_integrable d j t) (b.kernel_integrable d (j+1) t).aestronglyMeasurable
    hbound hi.norm (Filter.Eventually.of_forall fun ρ x _ => b.kernel_derivative d j x ρ)).2

lemma profile_iterated (d j : ℕ) : iteratedDeriv j (b.profile d 0) = b.profile d j := by
  induction j with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (b.profile_derivative d j t).deriv

lemma profile_smooth (d : ℕ) : ContDiff ℝ ∞ (b.profile d 0) := by
  have h (j : ℕ) : Differentiable ℝ (iteratedDeriv j (b.profile d 0)) := by
    rw [b.profile_iterated]
    exact fun t => (b.profile_derivative d j t).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun j _ => (h j).continuous, fun j _ => h j⟩

lemma profile_top (d : ℕ) :
    iteratedDeriv d (b.profile d 0) 0 = ∫ ρ, b.weight ρ * ρ^d := by
  simp [b.profile_iterated, profile, kernel]

theorem profile_top_pos (d : ℕ) : 0 < iteratedDeriv d (b.profile d 0) 0 := by
  rw [b.profile_top]
  obtain ⟨ρ,hρ⟩ := b.nonzero
  have hc : Continuous (fun x => b.weight x * x^d) :=
    b.continuous.mul (continuous_id.pow _)
  have hi : Integrable (fun x => b.weight x * x^d) :=
    hc.integrable_of_hasCompactSupport (b.compact.mul_right (f' := fun x => x^d))
  refine integral_pos_of_integrable_nonneg_nonzero (x := ρ) hc hi ?_
    (mul_ne_zero hρ (pow_ne_zero _ (b.positive_freq ρ hρ).ne'))
  intro t
  change 0 ≤ b.weight t * t^d
  by_cases ht : b.weight t = 0
  · rw [ht, zero_mul]
  exact mul_nonneg (b.nonneg t) (pow_nonneg (b.positive_freq t ht).le _)

end Band
end Polygon.Wave

