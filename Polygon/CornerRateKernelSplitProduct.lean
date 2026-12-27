import Polygon.CornerRateKernelSplitPoint

/-! Regrouping independent pairs by coordinate. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

lemma exchange (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    MeasurePreserving
      (fun z : (A × B) × (A × B) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h₂ := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν μ ν).symm _)
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν)
  have h₅ := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm _
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

lemma twin {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : A → B} {g : A → C}
    (h : MeasurePreserving (fun p => (f p, g p)) μ (ν.prod ρ)) :
    MeasurePreserving (fun p : A × A => ((f p.1, f p.2), (g p.1, g p.2)))
      (μ.prod μ) ((ν.prod ν).prod (ρ.prod ρ)) :=
  (exchange ν ρ).comp (h.prod h)

end Polygon.CornerRate.Kernel.Split

