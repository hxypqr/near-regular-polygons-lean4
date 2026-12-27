import Polygon.OrbitHexWaveGaussian

/-! Exact normal quadratic-phase identity via damping and Fourier inversion.
There is no use of conditionally convergent iterated integrals. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Filter Topology MeasureTheory Finset

structure Symbol (a A : V → ℂ) : Prop where
  physical : Integrable a
  frequency : Integrable A
  synthesis : ∀ x, a x = ∫ ξ, phase (pairing ξ x) * A ξ
  moment : Integrable (fun ξ => |Q ξ| * ‖A ξ‖)

variable {h t : ℝ} {a A : V → ℂ}

theorem Symbol.damped (S : Symbol a A) (h : ℝ) (ht : 0 < t) :
    (∫ x, kernel h t x * a x) = factor h t * ∫ ξ, dual h t ξ * A ξ := by
  let F := fun x ξ => kernel h t x * phase (pairing ξ x) * A ξ
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hp : Continuous (fun p : V × V => phase (pairing p.2 p.1)) := by
      unfold phase pairing
      fun_prop
    refine ((kernel_integrable h ht).mul_prod S.frequency).norm.mono'
      (((kernel_continuous h t).comp continuous_fst |>.mul hp).aestronglyMeasurable.mul
        S.frequency.aestronglyMeasurable.comp_snd) ?_
    filter_upwards with p
    simp only [Function.uncurry,F,norm_mul,norm_phase,mul_one,le_refl]
  calc
    _ = ∫ x, ∫ ξ, F x ξ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [S.synthesis,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun ξ => (mul_assoc _ _ _).symm))
    _ = ∫ ξ, ∫ x, F x ξ := integral_integral_swap hi
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      unfold F
      rw [integral_mul_const,fourier h ht,mul_assoc]

theorem Symbol.inversion (S : Symbol a A) (hh : 0 < h) :
    (∫ x, phase (Q x / h) * a x) = factor h 0 * ∫ ξ, phase (-h * Q ξ) * A ξ := by
  have h₁ : Tendsto (fun t => ∫ x, kernel h t x * a x) (𝓝[>] 0)
      (𝓝 (∫ x, phase (Q x / h) * a x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖a x‖)
      (Eventually.of_forall fun t =>
        (kernel_continuous h t).aestronglyMeasurable.mul S.physical.aestronglyMeasurable)
      ?_ S.physical.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (kernel_norm _ ht _)
    · filter_upwards with x
      rw [← kernel_zero hh]
      have hx : ContinuousAt (fun t => kernel h t x) 0 := by
        unfold kernel
        have hr i : ContinuousAt (fun t => (radius (sign i) h t)⁻¹) 0 :=
          (show ContinuousAt (radius (sign i) h) 0 by unfold radius;fun_prop).inv₀
            (radius_ne i hh)
        fun_prop
      exact (hx.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  have h₂ : Tendsto (fun t => ∫ ξ, dual h t ξ * A ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, phase (-h * Q ξ) * A ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖A ξ‖)
      (Eventually.of_forall fun t =>
        (dual_continuous h t).aestronglyMeasurable.mul S.frequency.aestronglyMeasurable)
      ?_ S.frequency.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (dual_norm _ ht _)
    · filter_upwards with ξ
      rw [← dual_zero]
      have hx : ContinuousAt (fun t => dual h t ξ) 0 := by unfold dual radius;fun_prop
      exact (hx.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  refine tendsto_nhds_unique h₁ (((factor_continuous hh).tendsto.mono_left
    nhdsWithin_le_nhds |>.mul h₂).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (S.damped h ht).symm

end Polygon.Hexagon.Packet.Quadratic
