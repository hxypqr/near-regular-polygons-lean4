import Polygon.CornerRateNested

/-! The first variation is the integral of support against the
deterministic surface-area measure. A four-direction bound controls
the squared circumradius and needs only marginal second moments. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {H : Set Plane} {ν : Measure ℝ} [IsFiniteMeasure ν]

def surfaceIntegral (ν : Measure ℝ) (H : Set Plane) : ℝ := ∫ θ, support H θ ∂ν

lemma support_prod (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hc : ∀ ω, IsCompact (L.path ω)) (hm : ProjectionMean L) :
    Integrable (Function.uncurry (fun θ ω => support (L.path ω) θ)) (ν.prod L.μ) := by
  haveI := L.prob
  have hmeas : Measurable (Function.uncurry (fun θ ω => support (L.path ω) θ)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => support_continuous (hc ω)) (support_measurable hc)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun θ => hm.integrable θ),?_⟩
  have he (θ : ℝ) : (∫ ω, ‖support (L.path ω) θ‖ ∂L.μ) = sqrt (π/8) := by
    simp_rw [fun ω => Real.norm_of_nonneg (support_nonneg_of_origin (hc ω) (L.origin ω) θ)]
    exact hm θ
  change Integrable (fun θ => ∫ ω, ‖support (L.path ω) θ‖ ∂L.μ) ν
  simp_rw [he]
  exact integrable_const _

lemma surface_mean (hc : ∀ ω, IsCompact (L.path ω)) (hm : ProjectionMean L)
    (hν : ν.real univ = perimeter K) :
    (∫ ω, surfaceIntegral ν (L.path ω) ∂L.μ) = sqrt (π/8)*perimeter K := by
  haveI := L.prob
  unfold surfaceIntegral
  rw [← integral_integral_swap (support_prod ν hc hm)]
  simp_rw [hm _]
  rw [integral_const,hν,smul_eq_mul,mul_comm]

lemma surface_bound (hc : IsCompact H) (h0 : 0 ∈ H)
    (hν : ν.real univ = perimeter K) {r : ℝ} (hs : H ⊆ closedBall 0 r) :
    ‖surfaceIntegral ν H‖ ≤ perimeter K * r := by
  rw [← hν,mul_comm]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall
    (fun θ => support_le hc ⟨_,h0⟩ θ hs))

def boxRadius (H : Set Plane) :=
  sqrt (support H 0 ^ 2 + support H π ^ 2 +
    (support H (π/2) ^ 2 + support H (-(π/2)) ^ 2))

lemma boxRadius_nonneg (H : Set Plane) : 0 ≤ boxRadius H := sqrt_nonneg _

private lemma coord_le {a b x : ℝ} (h₁ : x ≤ a) (h₂ : -x ≤ b) : x^2 ≤ a^2+b^2 := by
  rcases le_total 0 x with hx|hx
  · exact (pow_le_pow_left₀ hx h₁ 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h := pow_le_pow_left₀ (neg_nonneg.mpr hx) h₂ 2
  rw [neg_sq] at h
  exact h.trans (le_add_of_nonneg_left (sq_nonneg _))

lemma boxRadius_contains (hc : IsCompact H) : H ⊆ closedBall 0 (boxRadius H) := by
  intro x hx
  have h (θ) := (support_max hc ⟨_,hx⟩ θ).choose_spec.2.2 x hx
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (boxRadius_nonneg _)
  rw [boxRadius,sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simpa only [Real.norm_eq_abs,sq_abs] using
    add_le_add (coord_le (a:=support H 0) (b:=support H π) (x:=x 0)
      (by simpa [face] using h 0) (by simpa [face] using h π))
      (coord_le (a:=support H (π/2)) (b:=support H (-(π/2))) (x:=x 1)
        (by simpa [face] using h (π/2)) (by simpa [face] using h (-(π/2))))

lemma boxRadius_sq_integrable (h₂ : ProjectionSecond L) :
    Integrable (fun ω => boxRadius (L.path ω)^2) L.μ := by
  have he (ω : Ω) : boxRadius (L.path ω)^2 = support (L.path ω) 0 ^ 2 +
      support (L.path ω) π ^ 2 +
      (support (L.path ω) (π/2) ^ 2 + support (L.path ω) (-(π/2)) ^ 2) :=
    sq_sqrt (by positivity)
  simp_rw [he]
  exact ((h₂.integrable 0).add (h₂.integrable π)).add
    ((h₂.integrable (π/2)).add (h₂.integrable (-(π/2))))

end Polygon.CornerRate
