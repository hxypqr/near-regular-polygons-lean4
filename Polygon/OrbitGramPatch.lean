import Polygon.OrbitGramLocal
import Polygon.OrbitGramPositive
import Polygon.OrbitSpatialExactChart

/-! # A chart on the physical sample space with an explicit density on the zero section -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


open MeasureTheory

variable {E : Type} [MeasureSpace E]

structure Patch (G : CornerPlan e T X) (b u p : Samples k)
    (F : Variables k ≃ᵐ E) (D : Longitudinal.Chart k E) : Prop where
  frame_eq : D.frame = F
  isOpen : IsOpen D.U
  mem : ((u,p),0) ∈ D.U
  cover : D.g '' D.U ∈ 𝓝 ((u,p),0)
  analytic : ∀ v ∈ D.U, ContDiffAt ℝ ω D.g v
  nonzero : ∀ v ∈ D.U, (fderiv ℝ D.g v).det ≠ 0
  param : ∀ v ∈ D.U, (D.g v).1 = v.1
  exact_phase : ∀ v ∈ D.U,
    G.developedAction b (D.g v).1.1 (D.g v).1.2 (D.g v).2 = energy v
  forward : ∃ f : Variables k → Variables k, ContinuousOn f (D.g '' D.U) ∧
    ∀ v ∈ D.U, f (D.g v) = v
  on_axis : ∀ w : Samples k × Samples k, (w,0) ∈ D.U →
    D.g (w,0) = (w,0) ∧ 0 < (Gram.matrix (G.graphForm b) (w,0)).det ∧
      |(fderiv ℝ D.g (w,0)).det| = (√(Gram.matrix (G.graphForm b) (w,0)).det)⁻¹

theorem Spaced.patch (h : G.Spaced u) (hc : G.cuts.Nonempty) (hb : ∀ i, b i ^ 2 = 1)
    (hp : ∀ i, 0 < p i) (F : Variables k ≃ᵐ E) (hF : MeasurePreserving F) :
    ∃ D, G.Patch b u p F D := by
  let P : Variables k → Prop := fun v => G.Spaced v.1.1 ∧ ∀ i, 0 < v.1.2 i
  have hP : ∀ᶠ v in 𝓝 (((u,p),0) : Variables k), P v := by
    refine Eventually.and (continuousAt_fst.fst.eventually h.near) ?_
    refine eventually_all.mpr fun i => ?_
    have ha : Continuous (fun v : Variables k => v.1.2 i) := by fun_prop
    exact ha.continuousAt.eventually (lt_mem_nhds (hp i))
  have H (v : Variables k) (hv : P v) : Gram.Positive (G.graphForm b) v :=
    hv.1.positive hc hb hv.2 v.2
  obtain ⟨A,S⟩ := Gram.root_family (I:={v | P v}) H
  have S₀ := S ((u,p),0) hP.self_of_nhds
  obtain ⟨g,I⟩ := S₀.inverse (H _ hP.self_of_nhds)
  obtain ⟨U,ho,hz,hcov,hinj,hu⟩ := I.local_patch S₀ (hP.and (S₀.analytic.eventually (by simp)))
  let D : Longitudinal.Chart k E := ⟨F,hF,g,U,ho.measurableSet,hinj,fun v hv =>
    ((hu v hv).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt⟩
  refine ⟨D,rfl,ho,hz,hcov,fun v hv => (hu v hv).1,fun v hv => (hu v hv).2.1,
    fun v hv => by exact (congrArg Prod.fst (hu v hv).2.2.1 : (Gram.normal A (g v)).1 = v.1),?_,?_,?_⟩
  · intro v hv
    obtain ⟨_,_,he,_,hg,_⟩ := hu v hv
    have hx := (S _ hg.1).form.self_of_nhds (g v).2
    rw [hg.1.1.exact_form] at hx
    change G.developedAction b (g v).1.1 (g v).1.2 (g v).2 = energy v
    conv_rhs => rw [← he,energy]
    simp only [Gram.normal]
    linarith
  · refine ⟨Gram.normal A,?_,fun v hv => (hu v hv).2.2.1⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (hu v hv).2.2.2.2.1.2.continuousAt.continuousWithinAt
  · intro w hw
    obtain ⟨_,_,_,hp',_,hr⟩ := hu (w,0) hw
    have hr' := hr rfl (S _ hp'.1)
    exact ⟨hr'.fixed,hr'.density (S _ hp'.1) (H _ hp'.1)⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

