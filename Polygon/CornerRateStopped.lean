import Polygon.CornerRateIncrement
import Polygon.CornerRateStopping

/-! Derive grid symmetry from ordinary Gaussian increments. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

lemma reached_past (θ t : ℝ) {a b : Time} (h : a ≤ b) (γ : BridgePath) :
    past b γ ∈ reached θ t a ↔ γ ∈ reached θ t a := by
  constructor <;> rintro ⟨u,hu,hw⟩ <;> refine ⟨u,hu,?_⟩
  · rwa [past_apply,min_eq_left (hu.trans h)] at hw
  · rwa [past_apply,min_eq_left (hu.trans h)]

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

theorem Wiener.grid (D : B.Wiener) : B.CellSymmetry := by
  intro θ t _ a b hab S hS
  let T := reached θ t b \ reached θ t a
  let E := {p : BridgePath × ℝ | p.1 ∈ T ∧ face θ (p.1 b) + p.2 ∈ S}
  have hT : MeasurableSet T :=
    (reached_closed θ t b).measurableSet.diff (reached_closed θ t a).measurableSet
  have hc : Continuous (fun p : BridgePath × ℝ => face θ (p.1 b) + p.2) :=
    ((face θ).continuous_of_finiteDimensional.comp
       ((continuous_eval_const b).comp continuous_fst)).add continuous_snd
  have hE : MeasurableSet E := (measurable_fst hT).inter (hc.measurable hS)
  have hm : Measurable (fun ω => past b (B.W ω)) := (past b).measurable.comp B.path_measurable
  have hy : Measurable (fun ω => projected θ b (B.W ω)) := (projected θ b).measurable.comp B.path_measurable
  have he := DFunLike.congr_fun (D.past_symmetry θ b) E
  have hn : Measurable (fun ω => -projected θ b (B.W ω)) := hy.neg
  rw [Measure.map_apply (hm.prodMk hy) hE,Measure.map_apply (hm.prodMk hn) hE] at he
  have ht (ω : Ω) : past b (B.W ω) ∈ T ↔ ω ∈ B.cell θ t a b :=
    and_congr (reached_past θ t le_rfl _) (not_congr (reached_past θ t hab _))
  have h₁ : (fun ω => (past b (B.W ω), projected θ b (B.W ω))) ⁻¹' E =
      B.cell θ t a b ∩ B.last θ ⁻¹' S := by
    ext ω
    change (past b (B.W ω) ∈ T ∧ face θ (past b (B.W ω) b) + projected θ b (B.W ω) ∈ S) ↔ _
    rw [ht,past_apply,min_self,projected_apply,
      show face θ (B.W ω b) + (face θ (B.W ω endpoint)-face θ (B.W ω b)) =
        B.last θ ω by unfold last; ring]
    rfl
  have h₂ : (fun ω => (past b (B.W ω), -projected θ b (B.W ω))) ⁻¹' E =
      B.cell θ t a b ∩ (fun ω => 2*face θ (B.W ω b) - B.last θ ω) ⁻¹' S := by
    ext ω
    change (past b (B.W ω) ∈ T ∧ face θ (past b (B.W ω) b) + -projected θ b (B.W ω) ∈ S) ↔ _
    rw [ht,past_apply,min_self,projected_apply,
      show face θ (B.W ω b) + -(face θ (B.W ω endpoint)-face θ (B.W ω b)) =
        2*face θ (B.W ω b) - B.last θ ω by unfold last; ring]
    rfl
  rwa [h₁,h₂] at he

end Polygon.CornerRate.Motion
