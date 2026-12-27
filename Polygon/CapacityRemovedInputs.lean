import Polygon.CapacityRemovedIdentity
import Polygon.CapacityDensityInputs

/-! An input formulated on literal coordinate rectangles minus the
aligned inner bodies. Graph regions and one-dimensional strip integrals
are reconstructed internally. -/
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


def RemovedPatches (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (D : Calculus C.inclusion Ω W) (b : Boundary R → Ω) (q : ℝ → ℝ) : Prop :=
  ∃ e : Plane → Ω, Measurable e ∧ (∀ y : Boundary R, e y.val = b y) ∧
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ, ∃ ν : ℕ → Measure Ω,
      let f := fun k => height (F.bodies i k)
      let G := fun k => squared 1 (X k) (Z k)
      let E := fun k => e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, D.density ((P k).missing 0) =
        physicalPanel (E k) (F.bodies i k) (G k) a c d + ν k) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          TraceChart D f (fun k => ∫ y, (u k y)^2 ∂ν k) ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1

theorem RemovedPatches.density {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (h : RemovedPatches hn hR F D b q) : DensityPatches hn hR F D b q := by
  obtain ⟨e,he,hb,hh⟩ := h
  refine ⟨e,he,hb,?_⟩
  intro i a c ha hac hc
  obtain ⟨X,Z,ρ,hρ,hg,hm⟩ := hh i a c ha hac hc
  let E := fun k => e ∘ frame (F.c i k) (F.v i k)
  let G := fun k => squared 1 (X k) (Z k)
  have hs : Sections (F.bodies i) := F.sections i
  obtain ⟨r,hr,hp⟩ := hs.panel_eq ha hac hc E G
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hρ hr)
  obtain ⟨ν,hν,ht⟩ := hm d ⟨hd,(lt_min_iff.mp hd').1⟩
  have hu := hp d ⟨hd,(lt_min_iff.mp hd').2⟩
  refine ⟨X,Z,ν,hg,?_,?_⟩
  · filter_upwards [hu,hν] with k hk hν'
    exact hν'.trans (congrArg (· + ν k) hk.1.symm)
  intro χ hχ hχ'
  obtain ⟨t,u,hu',hb',hT,heq⟩ := ht χ hχ hχ'
  refine ⟨t,u,hu',hb',hT,?_⟩
  filter_upwards [hu,heq] with k hk heq'
  exact fun p hy => heq' p (hk.2 hy)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}


/-- No explicit spectral shifts, limiting measures or area estimates
are postulated for the cut. -/
def RemovedInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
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
      (∃ F : Frames n R (K ∘ ψ), RemovedPatches hn hR F D b q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem RemovedInputs.density {hn : 3 ≤ n} {hR : Regular n R}
    (h : RemovedInputs hn hR U g q) : DensityInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF⟩,hsec⟩ := h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF.density⟩,hsec⟩

theorem RemovedInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : RemovedInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.density.hinge hq

end Polygon.Capacity
