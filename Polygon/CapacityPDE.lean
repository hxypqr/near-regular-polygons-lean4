import Polygon.CapacitySpaces
import Polygon.CapacityArcData
import Polygon.CapacityQuotient
import Polygon.CapacitySeries

/-! A single variational and sector model for the qualitative and
quantitative parts of the convex cut lemma. -/
noncomputable section
namespace Polygon.Capacity
open Clusters Filter Set MeasureTheory

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ} {A : Measure (Boundary R) → Prop}

/-- The two domains have complete energy eigenbases in a common disk.
The remaining geometric condition concerns the classification of limits
supported on the boundary. The angular trace model only involves the
first outer eigenfunction on the removed sectors. -/
def PDEInputs (U : Atlas n R E) (g : ℕ → Boundary R → ℝ) (A : Measure (Boundary R) → Prop) : Prop :=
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
      (∀ hE φ μ, StrictMono φ → LawsConverge D hE φ μ →
        (∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) → A ((μ : Measure Ω).comap b)) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem PDEInputs.disk (h : PDEInputs U g A) : DiskInputs U g A := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,ha,_⟩ :=
    h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,hΩ,cΩ,mΩ,bΩ,hW,iW,S.pair,S.data,D,f,b,hb,hr,hM,hoff,ha⟩

end Polygon.Capacity
