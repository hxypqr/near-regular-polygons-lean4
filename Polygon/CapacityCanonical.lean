import Polygon.CapacityCanonicalLayout
import Polygon.CapacityChartInputs

/-! Specializing the projected test hypotheses to the coordinate
frames obtained by optimal registration of the inner bodies. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ} {R : Body} {K : ℕ → Body}
    {b : Boundary R → Ω}

/-- Local analytic data in the prescribed side frames. The graph in
the two integrals is the actual lower section of the aligned body. -/
def FramePatches (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (D : Calculus C.inclusion Ω W) (b : Boundary R → Ω) (q : ℝ → ℝ) : Prop :=
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (J : ℕ → ℝ) (X Z : ℕ → ℝ → ℝ → ℝ),
      Gradients J X Z (fun x => q (fold x)) a c ∧
      let f := fun k => height (F.bodies i k)
      let G := fun k => squared (J k) (X k) (Z k)
      (∀ᶠ k in atTop, stripEnergy (G k) (f k) a c ≤ (P k).energy 0) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)) (z : ℕ → ℝ),
          Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          TraceChart D f z ∧
          ∀ᶠ k in atTop, (∫ y, (u k y)^2 ∂D.density ((P k).missing 0)) =
            (∫ x in a..c, (χ x)^2 * ∫ y in (0:ℝ)..f k x, G k x y) + z k

def FramePatches.charts {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (h : FramePatches hn hR F D b q) :
    SideCharts D b n (fun p => radial n p.val) q where
  layout := Side.layout hn hR
  bodies := F.bodies
  sections := F.sections
  patch := h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

/-- The variational and sector model with no external boundary
parametrizations, side densities, or normalized local limits. -/
def FrameInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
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
      (∃ F : Frames n R (K ∘ ψ), FramePatches hn hR F D b q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem FrameInputs.chart {hn : 3 ≤ n} {hR : Regular n R}
    (h : FrameInputs hn hR U g q) :
    ChartInputs U g (fun p => radial n p.val) q := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF⟩,hsec⟩ := h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨hF.charts⟩,hsec⟩

theorem FrameInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : FrameInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.chart.hinge hq

end Polygon.Capacity
