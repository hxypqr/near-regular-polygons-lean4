import Polygon.OrbitSquareCoeffBounds
import Polygon.OrbitSquareFormsExpansion

/-! Uniform estimates for the integrated coefficient remainder and the
variation of the pulled-back mass on the weighted curves. -/

noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open MeasureTheory Filter Topology Square.Domain Tail.Physical

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

theorem form_control {R : Body} {a b c d : ℝ → Plane → ℝ}
    (ha : Uniform R a) (hb : Uniform R b) (hc : Uniform R c) (hd : Uniform R d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ F G : H R,
      |∫ p in R.pts, a t p * dx F p * dx G p +
        b t p * (dx F p * dy G p + dy F p * dx G p) +
        c t p * dy F p * dy G p + d t p * embed R F p * embed R G p| ≤
          C * ‖F‖ * ‖G‖ := by
  obtain ⟨ca,A,hA,h₁⟩ := ha
  obtain ⟨cb,B,hB,h₂⟩ := hb
  obtain ⟨cc,C,hC,h₃⟩ := hc
  obtain ⟨cd,D,hD,h₄⟩ := hd
  let T := A+B+C+D
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨T * (4 + ‖embed R‖^2), by positivity, ?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with t ha hb hc hd F G
  have h := squareForm_bound (R := R) (ca t).continuousOn (cb t).continuousOn
    (cc t).continuousOn (cd t).continuousOn ht
    (fun p hp => (ha p hp).trans (by unfold T; linarith))
    (fun p hp => (hb p hp).trans (by unfold T; linarith))
    (fun p hp => (hc p hp).trans (by unfold T; linarith))
    (fun p hp => (hd p hp).trans (by unfold T; linarith))
  rw [← squareForm_apply (ca t).continuousOn (cb t).continuousOn
    (cc t).continuousOn (cd t).continuousOn]
  exact (formNorm_apply _ F G).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))

theorem mass_control (R : Body) (x : Params) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ F G : H R,
      |Physical.pulledMass (curve x t) F G - inner ℝ (embed R F) (embed R G)| ≤
        C * |t| * ‖F‖ * ‖G‖ := by
  have hz : Uniform R (fun _ _ => 0) := uniform_of_continuous R _ continuous_const
  obtain ⟨C,hC,hc⟩ := form_control hz hz hz (uniform_d R x)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,density_eq x] with t ht hd F G
  have hbound := ht F G
  simp only [zero_mul, add_zero, zero_add] at hbound
  have h₁ : Integrable (fun p => embed R F p * embed R G p) (volume.restrict R.pts) :=
    ((Lp.memLp (embed R F)).integrable_mul (Lp.memLp (embed R G))).integrableOn
  have h₂ := weighted_product (R := R) ((uniform_d R x).1 t).continuousOn
    (Lp.memLp (embed R F)) (Lp.memLp (embed R G))
  have he : Physical.pulledMass (curve x t) F G =
      inner ℝ (embed R F) (embed R G) +
        t * ∫ p in R.pts, dRem x t p * embed R F p * embed R G p := by
    rw [Physical.pulledMass, square_mass, ← integral_const_mul,
      ← integral_add h₁ (h₂.const_mul t)]
    apply integral_congr_ae
    filter_upwards with p
    rw [hd p, det_rem]
    ring
  rw [he, add_sub_cancel_left, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans (le_of_eq (by ring))

end Polygon.OrbitFactor.Quad.Weighted
