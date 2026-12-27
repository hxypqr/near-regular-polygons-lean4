import Polygon.StrictSpace

/-! A pointwise bound for the cutoff derivative term suffices for
the Hilbert-space test. Only one value of the bounded operator in
that test is used, so a rank-one operator provides a witness. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter
open scoped RealInnerProductSpace

lemma operator_of_bound {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] {u : H} {v : W}
    {L : ℝ} (hL : 0 ≤ L) (h : ‖v‖ ≤ L*‖u‖) :
    ∃ B : H →L[ℝ] W, ‖B‖ ≤ L ∧ B u = v := by
  by_cases hu : u = 0
  · rw [hu,norm_zero,mul_zero] at h
    have hz : v = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    exact ⟨0,by simpa using hL,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hu
  refine ⟨(‖u‖^2)⁻¹ • (InnerProductSpace.toDual ℝ H u).smulRight v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ContinuousLinearMap.norm_smulRight_apply,LinearIsometryEquiv.norm_map,
      inv_mul_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by ring)
  rw [smul_apply,ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply,real_inner_self_eq_norm_sq,inv_smul_smul₀ (by positivity)]

theorem test_remainder {g t w : Strict.Vector} {u : Strict.Scalar} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ᵐ p ∂volume, ‖w p + t p - g p‖ ≤ L * ‖u p‖) :
    ∃ B : Strict.Scalar →L[ℝ] Strict.Vector, ‖B‖ ≤ L ∧ w = g + B u - t := by
  have hb : ‖w+t-g‖ ≤ L * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h,Lp.coeFn_sub (w+t) g,Lp.coeFn_add w t] with p hp hs ha
    rw [hs,Pi.sub_apply,ha,Pi.add_apply]
    exact hp
  obtain ⟨B,hB,hv⟩ := operator_of_bound hL hb
  exact ⟨B,hB,by rw [hv]; abel⟩

end Polygon.Capacity
