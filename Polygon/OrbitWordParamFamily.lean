import Polygon.OrbitWordParamJet

/-! # Uniform derivative estimates for jointly smooth compactly supported families -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Metric
open scoped ContDiff

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Differentiate only in the normal variable, retaining joint regularity in all variables. -/
lemma smooth_partial {f : X → Y → Z} {z : X × Y}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) :
    ContDiffAt ℝ ∞ (fun w : X × Y => fderiv ℝ (f w.1) w.2) z := by
  let r : (X × Y) × Y → X × Y := fun w => (w.1.1,w.2)
  have hr : ContDiffAt ℝ ∞ r (z,z.2) := by unfold r; fun_prop
  have hfr : ContDiffAt ℝ ∞ (Function.uncurry f) (r (z,z.2)) := hf
  have hc : ContDiffAt ℝ ∞ (Function.uncurry fun w : X × Y => f w.1) (z, z.2) :=
    hfr.comp _ hr
  exact hc.fderiv contDiffAt_snd (by simp)

lemma smooth_partial_iterated {f : X → Y → Z} {z : X × Y}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun w : X × Y => iteratedFDeriv ℝ j (f w.1) w.2) z := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Y Z).symm.contDiff.contDiffAt.comp _ hf
  | succ j ih =>
    have hs := smooth_partial (f := fun x => iteratedFDeriv ℝ j (f x)) ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Y) Z).symm.contDiff.contDiffAt.comp _ hs

theorem compact_jets {P : Set X} (hP : IsCompact P) (R : ℝ) (f : X → V m → ℂ)
    (hf : ∀ x ∈ P, ∀ y, ContDiffAt ℝ ∞ (Function.uncurry f) (x,y))
    (hs : ∀ x ∈ P, tsupport (f x) ⊆ closedBall 0 R) :
    ∃ M : ℝ, ∀ x ∈ P, Jet R M (f x) := by
  have hc := hP.prod (isCompact_closedBall (0:V m) R)
  have he (j : ℕ) : ∃ C : ℝ, ∀ z ∈ P ×ˢ closedBall (0:V m) R,
      ‖iteratedFDeriv ℝ j (f z.1) z.2‖ ≤ C :=
    hc.exists_bound_of_continuousOn fun z hz =>
      (smooth_partial_iterated (hf z.1 hz.1 z.2) j).continuousAt.continuousWithinAt
  choose B hB using he
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (order m)).image B).bddAbove
  refine ⟨M,fun x hx => ⟨?_,hs x hx,?_⟩⟩
  · exact contDiff_iff_contDiffAt.mpr fun y =>
      (hf x hx y).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · intro j hj y hy
    exact (hB j (x,y) ⟨hx,hy⟩).trans (hM ⟨j,hj,rfl⟩)

theorem smooth_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : X → (ι → ℝ) →L[ℝ] (ι → ℝ)} {x : X}
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (fun z => (A z).det) x := by
  change ContDiffAt ℝ ∞ (fun z => LinearMap.det (A z).toLinearMap) x
  simp only [← LinearMap.det_toMatrix',Matrix.det_apply',LinearMap.toMatrix'_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (contDiffAt_apply ℝ ℝ (σ i) _).comp _
    (hA.clm_apply (contDiffAt_const (c := Pi.single i 1)))

end Polygon.Transfer.NormalForm
