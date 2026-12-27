import Polygon.CapacityGradientInputs
import Polygon.CapacityL2Energy
import Polygon.CapacityLocalTest

/-! The paired Dirichlet-space version of the cut input. Scalar and
vector fields are genuine L² functions on the plane. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair Strict.Scalar V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω Strict.Vector} {q : ℝ → ℝ} {n : ℕ} {R : Body} {K : ℕ → Body}
    {b : Boundary R → Ω}

def SobolevPatches (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (D : Calculus C.inclusion Ω Strict.Vector) (b : Boundary R → Ω) (q : ℝ → ℝ) : Prop :=
  ∃ e : Plane → Ω, Measurable e ∧ (∀ y : Boundary R, e y.val = b y) ∧
  ActsPointwise D e ∧
  (∀ᶠ k in atTop, InnerDomain D (P k) (aligned (K k) R)) ∧
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ,
      let f := fun k => height (F.bodies i k)
      let E := fun k => e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, ∀ᵐ p ∂(volume.prod volume).restrict (Ioc a c ×ˢ Ioc (0:ℝ) d),
        D.grad ((P k).outerMode 0) (frame (F.c i k) (F.v i k) p) =
          X k p.1 p.2 • Side.turn (F.v i k) - Z k p.1 p.2 • F.v i k) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          LocalTest D e u f (F.c i) (F.v i) (fun k => aligned (K k) R) a c d ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1

theorem SobolevPatches.gradient {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (h : SobolevPatches hn hR F D b q) : GradientPatches hn hR F D b q := by
  obtain ⟨e,he,hb,hp,hz,hh⟩ := h
  refine ⟨e,he,hb,D.field,hp.planar he,hz.mono (fun _ hu => hu.zero),?_⟩
  intro i a c ha hac hc
  obtain ⟨X,Z,ρ,hρ,hg,hm⟩ := hh i a c ha hac hc
  refine ⟨X,Z,ρ,hρ,hg,?_⟩
  intro d hd
  obtain ⟨hu,ht⟩ := hm d hd
  refine ⟨hu,?_⟩
  intro χ hχ hs
  obtain ⟨t,u,hu',hb',hT,heq⟩ := ht χ hχ hs
  exact ⟨t,u,hu',hb',hT.chart he ((F.support i).mono fun _ h => h.2.1),heq⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}


/-- Exterior identification uses weak gradients of zero extensions and
classical gradient coordinates on the outer side rectangles. -/
def SobolevInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss U.Q (K i)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ (V Ω : Type)
      (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace V) (_ : TopologicalSpace.SeparableSpace V)
      (_ : MetricSpace Ω) (_ : CompactSpace Ω) (_ : MeasurableSpace Ω) (_ : BorelSpace Ω)
      (S : Spaces Strict.Scalar V (fun i => eigen (U.Q (K (ψ i)))) (fun i => eigen (K (ψ i))))
      (D : Calculus S.data.inclusion Ω Strict.Vector) (f : ℕ → C(Ω,ℝ)) (b : Boundary R → Ω),
      MeasurableEmbedding b ∧ Rotates (eigen R) g (fun j a => f j (b a)) ∧
      Nonempty (Moving D f) ∧ OffBoundary D b ∧
      (∃ F : Frames n R (K ∘ ψ), SobolevPatches hn hR F D b q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem SobolevInputs.gradient {hn : 3 ≤ n} {hR : Regular n R}
    (h : SobolevInputs hn hR U g q) : GradientInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨ψ,hψ,V,Ω,hV,iV,cV,sV,hΩ,cΩ,mΩ,bΩ,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF⟩,hsec⟩ := h K hK hp
  exact ⟨ψ,hψ,Strict.Scalar,V,Ω,Strict.Vector,inferInstance,inferInstance,hV,iV,inferInstance,cV,sV,
    hΩ,cΩ,mΩ,bΩ,inferInstance,inferInstance,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF.gradient⟩,hsec⟩

theorem SobolevInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : SobolevInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.gradient.hinge hq

end Polygon.Capacity
