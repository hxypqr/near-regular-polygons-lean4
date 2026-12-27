import Polygon.TailGram

/-! Coercivity on a fixed complex neighbourhood is uniform in h.
The mass term in A + h⁻² J* B J has nonnegative real part. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Tail ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def PositiveHalf (T : Operators F) := ∀ x, ‖x‖^2/2 ≤ (⟪x,T x⟫_ℂ).re

omit [CompleteSpace F] in
theorem positive_near {A : Operators F} (ha : ‖A - 1‖ ≤ 1/2) : PositiveHalf A := by
  intro x
  have he : ⟪x,(A - 1) x⟫_ℂ = ⟪x,A x⟫_ℂ - (‖x‖ : ℂ)^2 := by
    change ⟪x,A x - x⟫_ℂ = _
    rw [inner_sub_right,inner_self_eq_norm_sq_to_K]
    rfl
  have hb : |(⟪x,(A - 1) x⟫_ℂ).re| ≤ ‖x‖ * (1/2 * ‖x‖) :=
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left (((A - 1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _))
  rw [he,Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re,abs_le] at hb
  linarith [hb.1]

theorem PositiveHalf.invert {T : Operators F} (h : PositiveHalf T) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ 2 := by
  have hs (x : F) : ‖x‖ ≤ 2 * ‖T x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
    linarith [(Complex.abs_re_le_norm (⟪x,T x⟫_ℂ)).trans (norm_inner_le_norm _ _),
      le_abs_self (⟪x,T x⟫_ℂ).re,h x]
  have hi : AntilipschitzWith 2 T := T.antilipschitz_of_bound (by simpa using hs)
  have hc : IsClosed (T.range : Set F) := hi.isClosed_range T.uniformContinuous
  haveI := hc.completeSpace_coe
  have hr : T.range = ⊤ := by
    rw [← T.range.orthogonal_orthogonal,Submodule.eq_top_iff']
    intro v w hw
    have h0 : ⟪T w,w⟫_ℂ = 0 := hw _ ⟨w,rfl⟩
    have h1 : ⟪w,T w⟫_ℂ = 0 := by rw [← inner_conj_symm,h0];simp
    have hw' := h w
    rw [h1,Complex.zero_re] at hw'
    obtain rfl : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    exact inner_zero_left _
  have hu : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi.injective,LinearMap.range_eq_top.mp hr⟩
  refine ⟨hu,opNorm_le_bound _ (by norm_num) ?_⟩
  intro x
  have hx := hs (Ring.inverse T x)
  change ‖Ring.inverse T x‖ ≤ 2 * ‖(T * Ring.inverse T) x‖ at hx
  rw [Ring.mul_inverse_cancel _ hu] at hx
  exact hx

def pencil (J : F →L[ℂ] E) (A : Operators F) (B : Operators E) (h : ℝ) :=
  A + (↑((h^2)⁻¹:ℝ):ℂ) • gramCLM J B

theorem pencil_inverse (J : F →L[ℂ] E) {A : Operators F} {B : Operators E} (h : ℝ)
    (ha : ‖A - 1‖ ≤ 1/2) (hb : ‖B - 1‖ ≤ 1/2) :
    IsUnit (pencil J A B h) ∧ ‖Ring.inverse (pencil J A B h)‖ ≤ 2 := by
  apply PositiveHalf.invert
  intro x
  change ‖x‖^2/2 ≤ (⟪x,A x + (↑((h^2)⁻¹:ℝ):ℂ) • adjoint J (B (J x))⟫_ℂ).re
  rw [inner_add_right,inner_smul_right,adjoint_inner_right,Complex.add_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  exact (positive_near ha x).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (le_trans (by positivity) (positive_near hb (J x)))))

end Polygon.Hexagon.Packet
