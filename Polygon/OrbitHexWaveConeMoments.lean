import Polygon.OrbitHexWaveConeDistribution

/-! Repeated integration by parts of time moments. Each additional
factor of time removes a boundary term at the diffractive front. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Set
open scoped ContDiff

variable {A : ℝ → ℂ} {d : ℝ}

def moment (k : ℕ) (A : ℝ → ℂ) (t : ℝ) := (t:ℂ)^k * A t

def next (k : ℕ) (A : ℝ → ℂ) (t : ℝ) := ((k:ℂ)+1)*A t + (t:ℂ) * deriv A t

lemma next_smooth {t : ℝ} (ha : ContDiffAt ℝ ∞ A t) (k : ℕ) :
    ContDiffAt ℝ ∞ (next k A) t := by
  have hd : ContDiffAt ℝ ∞ (deriv A) t :=
    (ha.fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))
  exact (contDiffAt_const.mul ha).add (Complex.ofRealCLM.contDiff.contDiffAt.mul hd)

lemma next_zero (ha : A =ᶠ[𝓝 d] (0:ℝ → ℂ)) (k : ℕ) :
    next k A =ᶠ[𝓝 d] (0:ℝ → ℂ) := by
  filter_upwards [ha,ha.deriv] with t ht hd
  simp [next,ht,hd]

lemma moment_deriv {t : ℝ} (ha : ContDiffAt ℝ ∞ A t) (k : ℕ) :
    HasDerivAt (moment (k+1) A) (moment k (next k A) t) t := by
  have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have he := (hc.pow (k+1)).mul (ha.differentiableAt (by simp)).hasDerivAt
  convert he using 1 <;> first | rfl | (simp [moment,next,pow_succ]; ring)

lemma moment_step (hd : 0 < d) (ha : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ A t)
    (hz : A =ᶠ[𝓝 d] (0:ℝ → ℂ)) (k : ℕ) (q : ℝ) :
    |q| * ‖tail (moment (k+1) A) d q‖ = ‖tail (moment k (next k A)) d q‖ := by
  let w (t : ℝ) := phase (q*t)
  let z := (q:ℂ) * Complex.I
  have hp : Continuous w := by unfold w phase;fun_prop
  have hw (t : ℝ) : HasDerivAt w (z * w t) t := by
    have he := (((hasDerivAt_id' t).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert he using 1 <;> first | rfl | (simp [w,z,phase];ring)
  have h1 (t : ℝ) (ht : t ∈ uIcc 0 d) : ContDiffAt ℝ ∞ A t :=
    ha t (by rwa [uIcc_of_le hd.le] at ht)
  have hc : ContinuousOn (moment k (next k A)) (uIcc 0 d) :=
    (Complex.continuous_ofReal.pow k).continuousOn.mul
      (fun t ht => (next_smooth (h1 t ht) k).continuousAt.continuousWithinAt)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => moment_deriv (h1 t ht) k)
    (fun t _ => hw t) hc.intervalIntegrable ((continuous_const.mul hp).intervalIntegrable _ _)
  have he : (∫ t in (0:ℝ)..d, moment (k+1) A t * (z * w t)) =
      z * tail (moment (k+1) A) d q := by
    unfold tail
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  have h₀ : moment (k+1) A 0 = 0 := by simp [moment]
  have h₁ : moment (k+1) A d = 0 := by simp [moment,hz.self_of_nhds]
  rw [he,h₁,h₀,zero_mul,zero_mul,sub_zero,zero_sub] at h
  rw [← show ‖z‖ = |q| by simp [z],← norm_mul,h,norm_neg]
  rfl

theorem moment_bound (hd : 0 < d) (ha : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ A t)
    (hz : A =ᶠ[𝓝 d] (0:ℝ → ℂ)) (k : ℕ) :
    ∃ B : ℝ, ∀ q : ℝ, |q|^(k+1) * ‖tail (moment k A) d q‖ ≤ B := by
  induction k generalizing A with
  | zero =>
    have he : moment 0 A = A := by ext t; simp [moment]
    simpa [he] using tail_bound hd ha
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih (fun t ht => next_smooth (ha t ht) k) (next_zero hz k)
    refine ⟨B,fun q => ?_⟩
    rw [pow_succ,mul_assoc,moment_step hd ha hz]
    exact hB q

end Polygon.Hexagon.Packet.Front
