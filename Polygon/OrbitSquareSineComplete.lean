import Polygon.OrbitSquareSine

/-! Completeness holds already against integrable tests. After weighting
by the positive first sine use the cosine as a coordinate on [0,1].
Weierstrass approximation converts the polynomial tests to arbitrary
continuous tests, then distributional uniqueness gives the conclusion. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
open scoped Polynomial

variable {f : ℝ → ℝ}

private lemma continuous_test (hf : IntegrableOn f (Icc (0:ℝ) 1))
    (h : ∀ p : ℝ[X], (∫ x in Icc (0:ℝ) 1, p.eval (cos (π*x)) * f x) = 0)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in Icc (0:ℝ) 1, g x * f x) = 0 := by
  let N := ∫ x in Icc (0:ℝ) 1, ‖f x‖
  let A := ∫ x in Icc (0:ℝ) 1, g x * f x
  have hn : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  change A = 0
  by_contra ha
  let ε := ‖A‖ / (N+1)
  have he : 0 < ε := div_pos (norm_pos_iff.mpr ha) (by positivity)
  have hg' : Continuous (fun y => g (arccos y / π)) :=
    hg.comp (continuous_arccos.div_const _)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hg'.continuousOn ε he
  have he' : ‖A‖ ≤ ε * N := by
    have hi := IntegrableOn.continuousOn_mul
      (p.continuous.comp (show Continuous (fun x : ℝ => cos (π*x)) by fun_prop)).continuousOn
      hf isCompact_Icc
    simp only [Function.comp_apply] at hi
    rw [← sub_zero A, ← h p]
    unfold A N
    rw [← integral_sub (IntegrableOn.continuousOn_mul hg.continuousOn hf isCompact_Icc) hi,
      ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((show Integrable f (volume.restrict (Icc (0:ℝ) 1))
      from hf).norm.const_mul ε)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hh := hp (cos (π*x)) (cos_mem_Icc _)
    rw [arccos_cos (mul_nonneg pi_pos.le hx.1) (mul_le_of_le_one_right pi_pos.le hx.2),
      mul_div_cancel_left₀ _ pi_ne_zero, abs_sub_comm] at hh
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hlt := mul_lt_mul_of_pos_left (lt_add_one N) he
  rw [show ε * (N+1) = ‖A‖ from div_mul_cancel₀ _ (by positivity)] at hlt
  exact hlt.not_ge he'

theorem complete_Icc (hf : IntegrableOn f (Icc (0:ℝ) 1))
    (h : ∀ m : ℕ, 0 < m → (∫ x in Icc (0:ℝ) 1, f x * wave m x) = 0) :
    f =ᵐ[volume.restrict (Icc (0:ℝ) 1)] 0 := by
  have hi : Integrable (fun x => f x * wave 1 x) (volume.restrict (Icc (0:ℝ) 1)) :=
    hf.mul_continuousOn (wave_cont 1).continuousOn isCompact_Icc
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    (fun g hg _ => continuous_test hi (polynomial_test hf h) hg.continuous)
  have hm : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), x ∈ Ioo (0:ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hm, hz] with x hx hz
  have hp : 0 < wave 1 x := by
    rw [wave, Nat.cast_one, one_mul]
    exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
      (mul_lt_of_lt_one_right pi_pos hx.2)
  exact (mul_eq_zero.mp hz).resolve_right hp.ne'

theorem complete (hf : IntegrableOn f (Ioo (0:ℝ) 1))
    (h : ∀ m : ℕ, 0 < m → (∫ x in Ioo (0:ℝ) 1, f x * wave m x) = 0) :
    f =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0 := by
  unfold IntegrableOn at hf
  rw [restrict_Ioo_eq_restrict_Icc] at hf ⊢
  exact complete_Icc hf fun m hm => integral_Icc_eq_integral_Ioo.trans (h m hm)

end Polygon.Square.Sine
