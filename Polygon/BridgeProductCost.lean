import Polygon.CornerRateLargeDeviation

/-! # A product estimate for Gaussian linear tests

Splitting the dual cost of a pair avoids a compactness assumption on
sets of paths of bounded energy. -/
noncomputable section
namespace Polygon.CornerRate.Tight
open MeasureTheory ProbabilityTheory Real Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem centered_prod (hm : (∫ x, id x ∂μ) = 0) :
    (∫ x, id x ∂μ.prod μ) = 0 := by
  have hi := (IsGaussian.hasGaussianLaw_id (μ := μ.prod μ)).integrable
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ E E) (∫ x, id x ∂μ.prod μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    exact (measurePreserving_fst (μ := μ) (ν := μ)).hasLaw.integral_eq.trans hm
  · change (ContinuousLinearMap.snd ℝ E E) (∫ x, id x ∂μ.prod μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    exact (measurePreserving_snd (μ := μ) (ν := μ)).hasLaw.integral_eq.trans hm

def combined (A B : E →L[ℝ] ℝ) :=
  A.comp (ContinuousLinearMap.fst ℝ E E) + B.comp (ContinuousLinearMap.snd ℝ E E)

omit [CompleteSpace E] in
theorem combined_variance (A B : E →L[ℝ] ℝ) :
    Var[combined A B; μ.prod μ] = Var[A; μ] + Var[B; μ] := by
  have hg := IsGaussian.hasGaussianLaw_id (μ := μ)
  have hA : MemLp A 2 μ := (hg.map A).memLp_two
  have hB : MemLp B 2 μ := (hg.map B).memLp_two
  have h₁ : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have h := (indepFun_prod (μ := μ) (ν := μ) A.measurable B.measurable).variance_add
    (hA.comp_measurePreserving h₁) (hB.comp_measurePreserving h₂)
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (variance_map A.measurable.aemeasurable h₁.measurable.aemeasurable).symm.trans
      (by rw [h₁.map_eq])
  · exact (variance_map B.measurable.aemeasurable h₂.measurable.aemeasurable).symm.trans
      (by rw [h₂.map_eq])

omit [CompleteSpace E] in
theorem split_cost {d : ℝ} {x y : E}
    (h : ¬ ∃ A, (x,y) ∈ witness (μ.prod μ) d A) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ d ∧ (¬ ∃ A, x ∈ witness μ c A) ∧
      (¬ ∃ B, y ∈ witness μ (d-c) B) := by
  let L (v : E) (A : E →L[ℝ] ℝ) := A v - Var[A; μ]
  have bound (A B : E →L[ℝ] ℝ) : L x A + L y B ≤ d := by
    have ha : A x + B y ≤ d + Var[combined A B; μ.prod μ] :=
      le_of_not_gt fun hh => h ⟨combined A B,hh⟩
    rw [combined_variance] at ha
    unfold L
    linarith
  have hz (v : E) : L v 0 = 0 := by
    change 0 - Var[(0 : E → ℝ); μ] = 0
    rw [← covariance_self (by fun_prop)]
    simp
  have hub : d ∈ upperBounds (range (L x)) := by
    rintro _ ⟨A,rfl⟩
    simpa only [hz,add_zero] using bound A 0
  let c := sSup (range (L x))
  have hn : (range (L x)).Nonempty := range_nonempty _
  have hl (A) : L x A ≤ c := le_csSup ⟨d,hub⟩ (mem_range_self A)
  refine ⟨c,(hz x).symm.trans_le (hl 0),csSup_le hn hub,?_,?_⟩
  · rintro ⟨A,hA⟩
    change c + Var[A; μ] < A x at hA
    have hh := hl A
    unfold L at hh
    linarith
  · rintro ⟨B,hB⟩
    have hb : c ≤ d - L y B := by
      apply csSup_le hn
      rintro _ ⟨A,rfl⟩
      exact le_sub_iff_add_le.mpr (bound A B)
    change d-c + Var[B; μ] < B y at hB
    unfold L at hb
    linarith

end Polygon.CornerRate.Tight
