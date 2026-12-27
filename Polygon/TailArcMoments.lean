import Polygon.CornerRateArc
import Polygon.CornerRateProjection
import Polygon.CornerRateMoment

/-! # Integrable side data for marked fans

The bound for the quadratic fan sum is uniform in the directions.
Only the sines of the gaps have to stay away from zero. Integrability
itself holds for every finite list of directions and gaps, directly
from the closed-set estimate for the motion. -/

noncomputable section
namespace Polygon
namespace CornerRate
open Set Real Filter Topology Metric MeasureTheory Tangential Erosion

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}

/-- The constant for all fans whose gap sines are at least half the
regular value. -/
def fanBound (n : ℕ) : ℝ := (n:ℝ)*(4 / sin (turn n))

lemma fanBound_nonneg (hn : 3 ≤ n) : 0 ≤ fanBound n := by
  have hs := sin_pos_of_pos_of_lt_pi (turn_mem hn).1 (turn_mem hn).2
  unfold fanBound
  positivity

lemma gaps_near_turn (hn : 3 ≤ n) :
    ∀ᶠ δ : Fin n → ℝ in 𝓝 (fun _ => turn n),
      ∀ i, sin (turn n)/2 ≤ sin (δ i) := by
  have hs := sin_pos_of_pos_of_lt_pi (turn_mem hn).1 (turn_mem hn).2
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun δ : Fin n → ℝ => sin (δ i)) := by fun_prop
  exact ((hc.tendsto (fun _ : Fin n => turn n)).eventually
    (lt_mem_nhds (half_lt_self hs))).mono (fun _ h => le_of_lt h)

private lemma numerator_le {a b R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (δ : ℝ) :
    ‖a*b - (a^2+b^2)*cos δ/2‖ ≤ 2*R^2 := by
  have hr := (norm_nonneg _).trans ha
  have h₁ : ‖a*b‖ ≤ R^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul ha hb (norm_nonneg _) hr
  have h₂ : ‖(a^2+b^2)*cos δ/2‖ ≤ R^2 := by
    rw [norm_div,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ a^2+b^2),
      Real.norm_eq_abs (cos δ),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h : a^2+b^2 ≤ R^2+R^2 := by
      simpa only [Real.norm_eq_abs,sq_abs] using
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    linarith [mul_le_of_le_one_right (show 0 ≤ a^2+b^2 by positivity) (abs_cos_le_one δ)]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

lemma fanSum_bound (hn : 3 ≤ n) (θ δ : Fin n → ℝ)
    (hd : ∀ i, sin (turn n)/2 ≤ sin (δ i)) {H : Set Plane}
    (hc : IsCompact H) (h0 : 0 ∈ H) {R : ℝ} (hr : 0 ≤ R)
    (hs : H ⊆ closedBall 0 R) : ‖fanSum θ δ H‖ ≤ fanBound n * R^2 := by
  have ht := sin_pos_of_pos_of_lt_pi (turn_mem hn).1 (turn_mem hn).2
  have he (i : Fin n) : ‖gapSample H (θ i) (δ i)‖ ≤ (4 / sin (turn n))*R^2 := by
    have hd' := (half_pos ht).trans_le (hd i)
    unfold gapSample gapArea
    rw [norm_div,Real.norm_of_nonneg hd'.le]
    refine (div_le_div₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg hr 2))
      (numerator_le (support_le hc ⟨_,h0⟩ _ hs) (support_le hc ⟨_,h0⟩ _ hs) _)
      (half_pos ht) (hd i)).trans ?_
    exact le_of_eq (by ring)
  unfold fanSum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,fanBound,mul_assoc]
  exact le_rfl

namespace Motion

variable (B : Motion L)
include B

lemma height_sq_integrable (θ : ℝ) :
    Integrable (fun ω => support (L.path ω) θ ^ 2) L.μ := by
  refine B.quadratic_integrable _ ((support_measurable B.compact θ).pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) 1 zero_le_one ?_
  intro ω R _ hs
  have h := support_le (B.compact ω) ⟨_,L.origin ω⟩ θ hs
  simpa only [one_mul,Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2

lemma height_memLp (θ : ℝ) : MemLp (fun ω => support (L.path ω) θ) 2 L.μ :=
  (memLp_two_iff_integrable_sq (support_measurable B.compact θ).aestronglyMeasurable).mpr
    (B.height_sq_integrable θ)

lemma height_integrable (θ : ℝ) : Integrable (fun ω => support (L.path ω) θ) L.μ := by
  haveI := L.prob
  exact (B.height_memLp θ).integrable (by norm_num)

lemma height_mean (ht : ProjectionTail L) (θ : ℝ) :
    (∫ ω, support (L.path ω) θ ∂L.μ) = sqrt (π/8) := ht.mean B.compact θ

lemma fanSum_integrable (θ δ : Fin n → ℝ) :
    Integrable (fun ω => fanSum θ δ (L.path ω)) L.μ := by
  refine integrable_finsetSum _ (fun i _ => ?_)
  exact (((B.height_memLp (θ i)).integrable_mul (B.height_memLp (θ i+δ i))).sub
    ((((B.height_sq_integrable (θ i)).add (B.height_sq_integrable (θ i+δ i))).mul_const
      (cos (δ i))).div_const 2)).div_const _

lemma fan_bounds (hn : 3 ≤ n) (θ δ : Fin n → ℝ)
    (hd : ∀ i, sin (turn n)/2 ≤ sin (δ i)) {C : ℝ} (hC : fanBound n ≤ C) :
    ∀ᵐ ω ∂L.μ, ∀ R : ℝ, 0 ≤ R → L.path ω ⊆ closedBall 0 R →
      (∀ i, ‖support (L.path ω) (θ i)‖ ≤ R) ∧ ‖fanSum θ δ (L.path ω)‖ ≤ C*R^2 := by
  filter_upwards with ω R hR hs
  exact ⟨fun i => support_le (B.compact ω) ⟨_,L.origin ω⟩ (θ i) hs,
    (fanSum_bound hn θ δ hd (B.compact ω) (L.origin ω) hR hs).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩

lemma fan_contacts {θ δ : Fin n → ℝ} (F : Cyclic θ δ) :
    ∀ᵐ ω ∂L.μ, ∀ c R, 0 ≤ R → L.path ω ⊆ closedBall c R → ∀ i,
      Face R (δ (F.next.symm i)) (δ i) (F.left (L.path ω) i + Cyclic.right θ δ (L.path ω) i) := by
  filter_upwards with ω c R hR hs i
  rw [add_comm]
  exact support_contacts (B.compact ω) ⟨_,L.origin ω⟩ hR hs
    (F.gap (F.next.symm i)) (F.gap i) (θ i)

end Motion
end CornerRate
end Polygon
