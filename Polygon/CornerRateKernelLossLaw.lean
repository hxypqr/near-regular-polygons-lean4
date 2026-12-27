import Polygon.CornerRateKernelEndpoint

/-! Brownian scaling with the standard Gaussian endpoint, as an integral
over Wiener space. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Real ProbabilityTheory
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Motion

set_option maxHeartbeats 800000 in
lemma measurable_scaled_survival (K : Body) (t : ℝ) (x : Plane) :
    Measurable (fun v => standard.real (survives K t x (x + √(2*t) • v))) := by
  have h : Measurable (fun v : Plane => (x, x + √(2*t) • v)) := by fun_prop
  simpa only [Function.comp_def] using (measurable_survival K t).comp h

set_option maxHeartbeats 440000 in
lemma integral_as_expectation (K : Body) {t : ℝ} (ht : 0 < t) (x : Plane)
    (g : Plane → ℝ) (hg : Measurable g) :
    (∫ y, killed K t x y * g y) =
      ∫ p, standard.real (survives K t x (x + √(2*t) • planar p endpoint)) *
        g (x + √(2*t) • planar p endpoint) ∂standard := by
  let G := fun v : Plane => standard.real (survives K t x (x + √(2*t) • v)) *
    g (x + √(2*t) • v)
  have hG : Measurable G :=
    (measurable_scaled_survival K t x).mul (hg.comp (by fun_prop))
  have hm : Measurable (fun p => planar p endpoint) :=
    (evalAt _).measurable.comp planar.measurable
  have he := endpoint_integral G hG
  rw [integral_map hm.aemeasurable hG.aestronglyMeasurable] at he
  refine Eq.trans ?_ he.symm
  let F := fun y => killed K t x y * g y
  have h₁ : 0 < 2*t := by positivity
  have h₂ : 0 < √(2*t) := by positivity
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun y => F (x + y)) √(2*t) (hR := h₂.le)
  simp only [Plane, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, sq_sqrt h₁.le,
    integral_add_left_eq_self] at hs
  calc
    _ = 2*t * ∫ v : Plane, F (x + √(2*t) • v) := by
      rw [hs, mul_inv_cancel_left₀ h₁.ne']
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hd : dist x (x + √(2*t) • v) = √(2*t) * ‖v‖ := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg h₂.le]
      have hx : -(dist x (x + √(2*t) • v))^2 / (4*t) = -(‖v‖^2) / 2 := by
        rw [hd, mul_pow, sq_sqrt h₁.le]
        field_simp
        ring
      dsimp only [F, G, killed]
      rw [hx]
      field_simp
      ring

lemma mass_as_expectation (K : Body) {t : ℝ} (ht : 0 < t) (x : Plane) :
    (∫ y, killed K t x y) =
      ∫ p, standard.real (survives K t x (x + √(2*t) • planar p endpoint)) ∂standard := by
  simpa only [mul_one] using integral_as_expectation K ht x (fun _ => 1) measurable_const

end Polygon.CornerRate.Kernel
