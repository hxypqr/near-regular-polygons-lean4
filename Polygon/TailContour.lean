import Polygon.TailRay
import Polygon.TailExtension

/-! The contour integral of a squared resolvent trace, with its
normalization for U = 4πt times the heat trace. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real Metric OrbitMark OrbitFactor

def lo : ℂ := 1 - Complex.I
def hi : ℂ := 1 + Complex.I

lemma lo_re : lo.re = 1 := by simp [lo]
lemma hi_re : hi.re = 1 := by simp [hi]

abbrev Rays := Profile × Profile

variable {t : ℝ}

def contour (ht : 0 < t) : Rays →L[ℂ] ℂ :=
  (2*Complex.I) • (lo • ((laplace ht lo_re).comp (ContinuousLinearMap.fst ℂ Profile Profile))
    - hi • ((laplace ht hi_re).comp (ContinuousLinearMap.snd ℂ Profile Profile)))

def transform (ht : 0 < t) (H : ℝ) : Rays →L[ℂ] ℂ :=
  (Complex.ofReal (exp (-H*t))) • contour ht

lemma transform_bound (ht : 0 < t) {H A : ℝ} (P : Rays) (h : ‖P‖ ≤ A * (1+H)^2) :
    ‖transform ht H P‖ ≤ majorant t (‖contour ht‖ * A) H := by
  rw [transform,smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (((contour ht).le_opNorm P).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (exp_pos _).le).trans (by unfold majorant; apply le_of_eq; ring)

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}

/-- The resolvent traces have bounds polynomial in the gap level
and independent of heat time. The spectral identification is local. -/
structure Contours (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop where
  traces : ∃ c A : ℝ, 0 < c ∧ ∀ H, Level R H →
    ∃ F : W → Rays, AnalyticOnNhd ℂ F (ball 0 (window c H)) ∧
      (∀ z ∈ ball 0 (window c H), ‖F z‖ ≤ A * (1+H)^2) ∧
      ∀ t, ∀ ht : 0 < t, ∀ᶠ x in 𝓝 0,
        transform ht H (F (J x)) = Complex.ofReal (above (body hn hR x) t H)

theorem Contours.disks (h : Contours hn hR J) : Disks hn hR J where
  bounds t ht := by
    obtain ⟨c,A,hc,hA⟩ := h.traces
    refine ⟨c,‖contour ht‖ * A,hc,fun H hH => ?_⟩
    obtain ⟨F,hF,hb,hr⟩ := hA H hH
    exact ⟨transform ht H ∘ F,fun z hz => ((transform ht H).analyticAt _).comp (hF z hz),
      fun z hz => transform_bound ht _ (hb z hz),hr t ht⟩

end Polygon.Tail
