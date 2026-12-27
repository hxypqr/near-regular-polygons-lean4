import Polygon.CapacityPersistence
import Polygon.CapacitySideCharts
import Polygon.CapacityStripInputs

/-! Spectral projection and hinge response from coordinate data that
are fixed before passing to any weak limit of the energy densities. -/
noncomputable section
namespace Polygon.Capacity
open Clusters Filter Set MeasureTheory
open scoped Topology

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ} {s : Boundary R → ℝ} {q : ℝ → ℝ}

theorem Layout.range_fold {Y : Type*} [MeasurableSpace Y] {u : Y → ℝ} (L : Layout n u)
    (y : Y) : u y ∈ Icc 0 Side.edge := by
  by_cases hy : y ∈ ⋃ i, L.sides i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have he := L.folds i _ (L.inside i y hi)
    rw [L.inverse i y hi] at he
    rw [he]
    exact Ioc_subset_Icc_self (Side.fold_interior (L.inside i y hi))
  rw [L.vertices y hy]
  exact left_mem_Icc.mpr Side.edge_pos.le

/-- The moving-side charts are in the original projected spaces and
do not depend on the unknown limiting measure. -/
def ChartInputs (U : Atlas n R E) (g : ℕ → Boundary R → ℝ)
    (s : Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss U.Q (K i)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ (H V Ω W : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace H) (_ : CompleteSpace V) (_ : TopologicalSpace.SeparableSpace V)
      (_ : MetricSpace Ω) (_ : CompactSpace Ω) (_ : MeasurableSpace Ω) (_ : BorelSpace Ω)
      (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (S : Spaces H V (fun i => eigen (U.Q (K (ψ i)))) (fun i => eigen (K (ψ i))))
      (D : Calculus S.data.inclusion Ω W) (f : ℕ → C(Ω,ℝ)) (b : Boundary R → Ω),
      MeasurableEmbedding b ∧ Rotates (eigen R) g (fun j a => f j (b a)) ∧
      Nonempty (Moving D f) ∧ OffBoundary D b ∧
      Nonempty (SideCharts D b n s q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem ChartInputs.strips (h : ChartInputs U g s q) : StripInputs U g s q := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨charts⟩,hsec⟩ := h K hK hp
  refine ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,?_,hsec⟩
  intro _ φ μ hφ _ hs
  exact (charts.measured hb hs).subseq hφ

theorem ChartInputs.hinge (h : ChartInputs U g s q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut s q) := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨charts⟩,hsec⟩ := h K hK hp
  exact h.strips.hinge hq charts.layout.measurable_map charts.layout.range_fold K hK hp

end Polygon.Capacity
