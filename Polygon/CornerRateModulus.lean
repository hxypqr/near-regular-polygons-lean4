import Polygon.CornerRateBrownianReflection

/-! Measurable control of the modulus of continuity of projected paths. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

def exceeds (θ ε δ : ℝ) := {γ : BridgePath | ∃ u v, dist u v < δ ∧
  ε < dist (face θ (γ u)) (face θ (γ v))}

lemma exceeds_open (θ ε δ : ℝ) : IsOpen (exceeds θ ε δ) := by
  unfold exceeds
  simp only [setOf_exists]
  refine isOpen_iUnion fun u => isOpen_iUnion fun v => ?_
  by_cases h : dist u v < δ
  · simp only [h,true_and]
    exact isOpen_lt continuous_const
      (((face θ).continuous_of_finiteDimensional.comp (continuous_eval_const u)).dist
      ((face θ).continuous_of_finiteDimensional.comp (continuous_eval_const v)))
  · simp [h]

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} (B : Motion L)

lemma le_of_shrink {p : ENNReal} (U : ℝ → Set Ω) (hm : ∀ δ, MeasurableSet (U δ))
    (hmono : Monotone U) (hp : ∀ δ > 0, p ≤ L.μ (U δ))
    {V : Set Ω} (hv : ∀ ω, (∀ δ > 0, ω ∈ U δ) → ω ∈ V) : p ≤ L.μ V := by
  haveI := L.prob
  let d := fun n : ℕ => ((1:ℝ)/2)^n
  have ha : Antitone (U ∘ d) :=
    hmono.comp_antitone (pow_right_anti₀ (by norm_num) (by norm_num))
  have hl := tendsto_measure_iInter_atTop (μ := L.μ)
    (fun i => (hm (d i)).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  refine le_trans (ge_of_tendsto' hl (fun i => hp (d i) (by unfold d; positivity))) ?_
  apply measure_mono
  intro ω hω
  apply hv ω
  intro δ hδ
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (show (1:ℝ)/2 < 1 by norm_num)
  exact hmono hn.le (mem_iInter.mp hω n)

lemma le_of_exceeds (θ ε : ℝ) (he : 0 < ε) (T V : Set Ω)
    (hT : MeasurableSet T) (hV : MeasurableSet V) {p : ENNReal}
    (h : ∀ δ > 0, p ≤ L.μ (T ∩ (V ∪ B.W ⁻¹' exceeds θ ε δ))) :
    p ≤ L.μ (T ∩ V) := by
  refine le_of_shrink (L := L) _ (fun δ => hT.inter (hV.union
    (B.path_measurable (exceeds_open θ ε δ).measurableSet))) ?_ h ?_
  · rintro x y hxy ω ⟨hw,h'|⟨u,v,h₁,h₂⟩⟩
    · exact ⟨hw,Or.inl h'⟩
    · exact ⟨hw,Or.inr ⟨u,v,h₁.trans_le hxy,h₂⟩⟩
  intro ω hw
  have hc := (face θ).continuous_of_finiteDimensional.comp (B.W ω).continuous
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε he
  refine ⟨(hw δ hδ).1,?_⟩
  rcases (hw δ hδ).2 with h' | ⟨u,v,hu,hv⟩
  · exact h'
  exact False.elim (hv.not_ge (hd hu).le)

end Polygon.CornerRate.Motion
