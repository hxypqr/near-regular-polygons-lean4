import Polygon.CornerRatePast

/-! Centered Brownian covariance implies zero initial value. -/

noncomputable section
namespace Polygon.CornerRate.Motion.Wiener
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

lemma coordinate (D : B.Wiener) (θ : ℝ) :
    ∀ᵐ ω ∂L.μ, face θ (B.W ω startTime) = 0 := by
  haveI := L.prob
  let A := (face θ).toContinuousLinearMap.comp (evalAt startTime)
  let X := fun ω => face θ (B.W ω startTime)
  have hg : HasGaussianLaw X L.μ := D.gaussian.map A
  have h := D.covar A (ray 1 θ) startTime
  simp_rw [Contact.ray_inner] at h
  have he : past startTime (terminalLine (ray 1 θ)) = 0 := by
    ext u : 1
    rw [past_apply,min_eq_right (show startTime ≤ u from u.property.1)]
    change (0:ℝ) • ray 1 θ = 0
    rw [zero_smul]
  change cov[X,X; L.μ] = _ at h
  rw [covariance_self hg.aemeasurable,he,map_zero] at h
  have he' : evariance X L.μ = 0 := by
    rw [← ofReal_variance hg.memLp_two,h,ENNReal.ofReal_zero]
  have hr := (evariance_eq_zero_iff hg.aemeasurable).mp he'
  have hc : (∫ ω, X ω ∂L.μ) = 0 := D.centered θ startTime
  rw [hc] at hr
  exact hr

theorem start (D : B.Wiener) : ∀ᵐ ω ∂L.μ, B.W ω startTime = 0 := by
  filter_upwards [D.coordinate 0,D.coordinate (π/2)] with ω h₁ h₂
  simp [face] at h₁ h₂
  ext i
  fin_cases i
  · exact h₁
  · exact h₂

end Polygon.CornerRate.Motion.Wiener
