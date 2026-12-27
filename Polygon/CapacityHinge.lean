import Polygon.CapacityPush
import Polygon.CutResponse

/-! From a concrete convex density on the folded sides to the geometric
measure input of the spectral response theorem. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Filter Set
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {q : ℝ → ℝ} {μ : Measure Y}

/-- The test measure on the folded half-side has a vertex atom and a
density q h, with h nonnegative, convex and zero at the midpoint. -/
def ConvexCut (s : Y → ℝ) (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ (c : ℝ) (h : ℝ → ℝ), 0 ≤ c ∧ Side.Profile h ∧
    IntegrableOn (fun x => q x * h x) (Ioc 0 Side.edge) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 Side.edge) →
      (∫ a, f (s a) ∂μ) = c*f 0 + ∫ x in Ioc (0:ℝ) Side.edge, q x * f x * h x

lemma test_integrable {h f : ℝ → ℝ}
    (hi : IntegrableOn (fun x => q x * h x) (Ioc 0 Side.edge))
    (hf : ContinuousOn f (Icc 0 Side.edge)) :
    IntegrableOn (fun x => q x * f x * h x) (Ioc 0 Side.edge) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h₁ : AEStronglyMeasurable f (volume.restrict (Ioc 0 Side.edge)) :=
    (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h₂ : ∀ᵐ x ∂volume.restrict (Ioc 0 Side.edge), ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  exact (hi.mul_bdd h₁ h₂).congr (Eventually.of_forall fun x => mul_right_comm _ _ _)

theorem ConvexCut.hinge (h : ConvexCut s q μ) (hq : ContinuousOn q (Icc 0 Side.edge)) :
    HingeCut s q μ := by
  obtain ⟨c,h,hc,hconv,hi,he⟩ := h
  refine ⟨ENNReal.ofReal c • Measure.dirac 0 + Side.layers h,?_⟩
  intro f hf
  let F := Side.test (fun x => q x * f x) (f 0)
  obtain ⟨hi',he'⟩ := Side.layer_integral hconv (hq.mul hf) (test_integrable hi hf) (f 0)
  have hd : Integrable F (ENNReal.ofReal c • Measure.dirac 0) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  change _ = ∫ a, F a ∂(ENNReal.ofReal c • Measure.dirac 0 + Side.layers h)
  have hz : F 0 = f 0 := by simp [F,Side.test]
  rw [integral_add_measure hd hi',integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal hc,smul_eq_mul,hz,he f hf]
  exact congrArg (fun v => c*f 0+v) he'.symm

end Polygon.Capacity
