import Polygon.OrbitSectorSine

/-! # Pointwise sine inversion with absolutely summable coefficients -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

private lemma basis_ortho (n m : ℕ) :
    (∫ a, basisFun n a * basisFun m a ∂unit) = if n = m then 1 else 0 := by
  simp_rw [basisFun,mul_mul_mul_comm (sqrt 2) _ (sqrt 2)]
  rw [integral_const_mul,mul_self_sqrt (by norm_num),
    Square.Sine.orthogonal (Nat.succ_pos n) (Nat.succ_pos m)]
  split_ifs <;> norm_num <;> omega

private lemma basis_int {g : ℝ → ℝ} (hg : Integrable g unit) (n : ℕ) :
    Integrable (fun a => basisFun n a * g a) unit := by
  apply (hg.norm.const_mul (sqrt 2)).mono'
    ((basis_cont n).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with a
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (basis_bound _ _) (norm_nonneg _)

variable {c : ℕ → ℝ}

private lemma coef_cont (hc : Summable c) : Continuous (fun a => ∑' n, c n * basisFun n a) := by
  apply continuous_tsum (fun n => continuous_const.mul (basis_cont n))
    (hc.norm.mul_right (sqrt 2))
  intro n a
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (basis_bound _ _) (norm_nonneg _)

private lemma coef_exact (hc : Summable c) (m : ℕ) :
    (∫ a, basisFun m a * (∑' n, c n * basisFun n a) ∂unit) = c m := by
  let U := fun n a => basisFun m a * (c n * basisFun n a)
  have hi (n) : Integrable (U n) unit :=
    (((basis_cont m).mul (continuous_const.mul
      (basis_cont n))).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hs : Summable (fun n => ∫ a, ‖U n a‖ ∂unit) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ (hc.norm.mul_right 2)
    intro n
    have he : (∫ _ : ℝ, ‖c n‖ * 2 ∂unit) = ‖c n‖ * 2 := by
      simp [unit,Real.volume_real_Ioo]
    apply le_trans _ he.le
    apply integral_mono (hi n).norm (integrable_const _)
    intro a
    change ‖U n a‖ ≤ ‖c n‖ * 2
    rw [show U n a = c n * (basisFun m a * basisFun n a) by unfold U;ring,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (mul_le_mul (basis_bound m a) (basis_bound n a) (norm_nonneg _) (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (by norm_num))
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have he (n) : (∫ a, U n a ∂unit) = if m = n then c n else 0 := by
    simp_rw [U,mul_left_comm (basisFun m _) (c n)]
    rw [integral_const_mul,basis_ortho]
    split_ifs <;> simp
  simp_rw [he]
  simp

theorem invert {f : ℝ → ℝ} {a : ℝ} (hi : Integrable f unit)
    (hf : ContinuousAt f a) (ha : a ∈ Ioo (0:ℝ) 1)
    (hc : Summable c) (h : ∀ n, (∫ b, basisFun n b * f b ∂unit) = c n) :
    HasSum (fun n => c n * basisFun n a) (f a) := by
  let g := fun a => ∑' n, c n * basisFun n a
  have hg : Continuous g := coef_cont hc
  have hj : Integrable g unit :=
    hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hz : f-g =ᵐ[unit] 0 := by
    apply Square.Sine.complete (hi.sub hj)
    rintro (_|m) hm
    · omega
    have he : (∫ b, basisFun m b * (f b - g b) ∂unit) = 0 := by
      simp_rw [mul_sub]
      rw [integral_sub (basis_int hi m) (basis_int hj m),h,coef_exact hc,sub_self]
    simp_rw [basisFun,mul_assoc,mul_comm (Square.Sine.wave (m+1) _)] at he
    rw [integral_const_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have he : f a = g a := by
    by_contra hne
    have hl : ∀ᶠ b in 𝓝 a, (f-g) b ≠ 0 ∧ b ∈ Ioo (0:ℝ) 1 :=
      ((hf.sub hg.continuousAt).eventually_ne (sub_ne_zero.mpr hne)).and
        (isOpen_Ioo.mem_nhds ha)
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hl
    have hm : volume (Metric.ball a r) = 0 := by
      rw [EventuallyEq,ae_iff,unit,Measure.restrict_apply' measurableSet_Ioo] at hz
      apply measure_mono_null _ hz
      intro b hb
      exact hr' hb
    exact ((Metric.isOpen_ball.measure_pos volume ⟨_,Metric.mem_ball_self hr⟩).ne') hm
  rw [he]
  exact (Summable.of_norm_bounded (hc.norm.mul_right (sqrt 2)) (fun n => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (basis_bound _ _) (norm_nonneg _))).hasSum

end CornerRate.Sector
end Polygon
