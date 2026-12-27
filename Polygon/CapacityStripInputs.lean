import Polygon.CapacityMeasured

/-! Connecting patchwise tests and unscaled contact graphs to the
quantitative and qualitative spectral conclusions. -/
noncomputable section
namespace Polygon.Capacity
open Clusters Filter Set MeasureTheory
open scoped Topology

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ} {s : Boundary R → ℝ} {q : ℝ → ℝ}

/-- The ambient eigenbasis and sector assumptions are those of
PDEInputs. On the sides only coordinate charts, continuous test
identities and a trace extension test are required. -/
def StripInputs (U : Atlas n R E) (g : ℕ → Boundary R → ℝ)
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
      (∀ hE φ μ, ∀ hφ : StrictMono φ, LawsConverge D hE φ μ →
        (∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) →
        MeasuredCut (C := S.data.subseq hφ) D μ b n s q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem StripInputs.graphs (h : StripInputs U g s q) (hq : Hinge.Weight q) :
    PDEInputs U g (GraphCut n s q) := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,ha,hsec⟩ :=
    h K hK hp
  refine ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,?_,hsec⟩
  intro e φ μ hφ hw hs
  have hw' : LawsConverge (C := S.data.subseq hφ) D (fun i => e (φ i)) id μ := hw
  have ht := Selection.spectral_continuity scaled_inclusion (U.close hK) 0
  exact (ha e φ μ hφ hw hs).graphs hb hs hq hw' (ht.comp (hψ.comp hφ).tendsto_atTop)

theorem StripInputs.hinge (h : StripInputs U g s q) (hq : Hinge.Weight q)
    (hs : Measurable s) (hr : ∀ y, s y ∈ Icc 0 Side.edge) :
    PDEInputs U g (HingeCut s q) :=
  (h.graphs hq).of_graphs hq hs hr

end Polygon.Capacity
