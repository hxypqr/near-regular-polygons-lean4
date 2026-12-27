import Polygon.OrbitHexWaveConeLag
import Polygon.OrbitHexWaveFourier

/-! Distributional differentiation of the front with a smooth time cutoff.
The boundary term gives the delta coefficient and the remaining
positive-time Fourier integral gains one power of the frequency. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Set Transfer
open scoped ContDiff

def response (F : ℝ → ℂ) (d : ℝ) (χ : ℝ → ℂ) (q : ℝ) :=
  -(∫ t in (0:ℝ)..d, F t * deriv (fun x => χ x * phase (q*x)) t)

def tail (A : ℝ → ℂ) (d q : ℝ) :=
  ∫ t in (0:ℝ)..d, A t * phase (q*t)

variable {d : ℝ} {χ F A : ℝ → ℂ}

theorem step_response (hd : 0 < d) (hF : ∀ t ∈ Icc 0 d, AnalyticAt ℝ F t)
    (hχ : ContDiff ℝ ∞ χ) (hl : χ 0 = 1) (hr : χ d = 0) (q : ℝ) :
    response F d χ q = F 0 + tail (deriv F * χ) d q := by
  let g := fun x => χ x * phase (q*x)
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun x : ℝ => χ x * Complex.exp (Complex.ofRealCLM (q*x) * Complex.I))
    fun_prop
  have h1 (t : ℝ) (ht : t ∈ uIcc 0 d) : AnalyticAt ℝ F t :=
    hF t (by rwa [uIcc_of_le hd.le] at ht)
  have hdF : ContinuousOn (deriv F) (uIcc 0 d) :=
    fun t ht => (h1 t ht).deriv.continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => (h1 t ht).differentiableAt.hasDerivAt)
    (fun t _ => (hg.differentiable (by simp) t).hasDerivAt)
    hdF.intervalIntegrable ((hg.continuous_deriv (by simp)).intervalIntegrable _ _)
  have h0 : g 0 = 1 := by simp [g,hl,phase]
  have he : g d = 0 := by simp [g,hr]
  unfold response
  rw [h,he,h0,mul_zero,mul_one,zero_sub,neg_sub,sub_neg_eq_add,add_comm]
  simp only [tail,Pi.mul_apply,mul_assoc,g]

theorem tail_bound (hd : 0 < d) (ha : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ A t) :
    ∃ B : ℝ, ∀ q : ℝ, |q| * ‖tail A d q‖ ≤ B := by
  have h1 (t : ℝ) (ht : t ∈ uIcc 0 d) : ContDiffAt ℝ ∞ A t :=
    ha t (by rwa [uIcc_of_le hd.le] at ht)
  have hc : ContinuousOn (deriv A) (uIcc 0 d) :=
    fun t ht => (((h1 t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  refine ⟨‖A d‖ + ‖A 0‖ + B * |d-0|,fun q => ?_⟩
  let w (t : ℝ) := phase (q*t)
  let z := (q:ℂ) * Complex.I
  have hp : Continuous w := by unfold w phase;fun_prop
  have hw (t : ℝ) : HasDerivAt w (z * w t) t := by
    have he := (((hasDerivAt_id' t).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert he using 1 <;> first | rfl | (simp [w,z,phase];ring)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => ((h1 t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => hw t) hc.intervalIntegrable ((continuous_const.mul hp).intervalIntegrable _ _)
  have he : (∫ t in (0:ℝ)..d, A t * (z * w t)) = z * tail A d q := by
    unfold tail
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  have hn (t : ℝ) : ‖w t‖ = 1 := norm_phase _
  have hz : ‖z‖ = |q| := by simp [z]
  rw [← hz,← norm_mul,← he,h]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) ?_
  · simp only [norm_mul,hn,mul_one]
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [norm_mul,hn,mul_one]
    exact hB _ (uIoc_subset_uIcc ht)

end Polygon.Hexagon.Packet.Front
