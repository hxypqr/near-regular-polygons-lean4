import Polygon.CapacityFold
import Polygon.CapacityCuts

/-! From the individual edge densities and corner masses to the
projected spectral limits. No symmetry of the individual cut is assumed. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Set Filter Clusters

namespace Side

lemma fold_maps : MapsTo fold (uIcc (0:ℝ) 1) (Icc 0 edge) := by
  rw [uIcc_of_le zero_le_one]
  intro x hx
  refine ⟨le_min hx.1 (sub_nonneg.mpr hx.2),?_⟩
  unfold fold edge
  by_cases h : x ≤ 1/2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma fold_cont : Continuous fold := continuous_id.min (continuous_const.sub continuous_id)

lemma density_fold {q h : ℝ → ℝ}
    (hi : IntervalIntegrable (fun x => q (fold x) * h x) volume 0 1) :
    IntegrableOn (fun x => q x * both h x) (Ioc 0 edge) := by
  have h₁ := (integral_fold hi).1.1
  apply h₁.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  dsimp only [both]
  rw [fold_right,fold_left hx,mul_add]

lemma test_fold {q h f : ℝ → ℝ}
    (hi : IntervalIntegrable (fun x => q (fold x) * h x) volume 0 1)
    (hf : ContinuousOn f (Icc 0 edge)) :
    (∫ x in (0:ℝ)..1, q (fold x) * h x * f (fold x)) =
      ∫ x in Ioc 0 edge, q x * f x * both h x := by
  have h₁ := hi.mul_continuousOn (hf.comp fold_cont.continuousOn fold_maps)
  refine (integral_fold h₁).2.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  dsimp only [both,Function.comp_apply]
  rw [fold_right,fold_left hx]
  ring

end Side

open Side
variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {q : ℝ → ℝ} {μ : Measure Y}

/-- The separate side functions are convex and nonnegative on the open
unit interval and vanish at their midpoints. Endpoint atoms are retained
in the total vertex mass c. -/
def SideCut (n : ℕ) (s : Y → ℝ) (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ (c : ℝ) (h : Fin n → ℝ → ℝ), 0 ≤ c ∧ (∀ i, Full (h i)) ∧
    (∀ i, IntervalIntegrable (fun x => q (fold x) * h i x) volume 0 1) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 edge) →
      (∫ a, f (s a) ∂μ) = c*f 0 +
        ∑ i, ∫ x in (0:ℝ)..1, q (fold x) * h i x * f (fold x)

theorem SideCut.convex (h : SideCut n s q μ) : ConvexCut s q μ := by
  obtain ⟨c,h,hc,hh,hi,ht⟩ := h
  refine ⟨c,(fun x => ∑ i, both (h i) x),hc,
    sum_profiles (fun i => both (h i)) (fun i => (hh i).profile),?_,?_⟩
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => density_fold (hi i))
  intro f hf
  simp_rw [ht f hf,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => test_integrable (density_fold (hi i)) hf)]
  exact congrArg (c*f 0 + ·) (Finset.sum_congr rfl (fun i _ => test_fold (hi i) hf))

theorem SideCut.hinge (h : SideCut n s q μ) (hq : ContinuousOn q (Icc 0 edge)) :
    HingeCut s q μ := h.convex.hinge hq

variable {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

theorem PDEInputs.of_sides {s : Boundary R → ℝ} (h : PDEInputs U g (SideCut n s q))
    (hq : ContinuousOn q (Icc 0 edge)) : PDEInputs U g (HingeCut s q) :=
  h.mono (fun _ hμ => hμ.hinge hq)

end Polygon.Capacity
