import Polygon.CornerRatePast

/-! The standard Wiener data in terms of two evaluation times suffice.
Integrating scalar multiples of the path upgrades them to arbitrary
continuous linear functionals. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

structure Brownian (B : Motion L) : Prop where
  gaussian : HasGaussianLaw B.W L.μ
  centered : ∀ (v : Plane) (b : Time), (∫ ω, ⟪v,B.W ω b⟫ ∂L.μ) = 0
  second : ∀ (v : Plane) (b u : Time),
    (∫ ω, ⟪v,B.W ω b⟫ • B.W ω u ∂L.μ) = (min u b).val • v

theorem Brownian.wiener (D : B.Brownian) : B.Wiener where
  gaussian := D.gaussian
  centered θ b := by
    have h := D.centered (ray 1 θ) b
    simp_rw [Contact.ray_inner] at h
    exact h
  covar A v b := by
    haveI := L.prob
    let Y := fun ω => ⟪v,B.W ω b⟫
    have hy : MemLp Y 2 L.μ :=
      (D.gaussian.map ((InnerProductSpace.toDual ℝ Plane v).comp (evalAt b))).memLp_two
    have hi : Integrable (Y • B.W) L.μ := memLp_one_iff_integrable.mp
      (D.gaussian.memLp_two.smul hy)
    have he : (∫ ω, (Y • B.W) ω ∂L.μ) = past b (terminalLine v) := by
      ext u : 1
      change evalAt u (∫ ω, (Y • B.W) ω ∂L.μ) = _
      rw [← (evalAt u).integral_comp_comm hi]
      exact D.second v b u
    change cov[A ∘ B.W,Y; L.μ] = _
    rw [covariance_eq_sub (D.gaussian.map A).memLp_two hy,
      show (∫ ω, Y ω ∂L.μ) = 0 from D.centered v b,mul_zero,sub_zero,
      ← he,← A.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with ω
    change A (B.W ω) * Y ω = A (Y ω • B.W ω)
    rw [map_smul,smul_eq_mul,mul_comm]

end Polygon.CornerRate.Motion
