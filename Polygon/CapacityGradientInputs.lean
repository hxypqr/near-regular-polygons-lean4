import Polygon.CapacityExterior
import Polygon.CapacityRemovedInputs

/-! A version using only the underlying energy measure on the plane,
zero extension, and the local gradient of the outer ground state.
No decomposition of the projection error measure is assumed. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ} {R : Body} {K : ℕ → Body}
    {b : Boundary R → Ω}


def GradientPatches (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (D : Calculus C.inclusion Ω W) (b : Boundary R → Ω) (q : ℝ → ℝ) : Prop :=
  ∃ e : Plane → Ω, Measurable e ∧ (∀ y : Boundary R, e y.val = b y) ∧
  ∃ B : V → Plane → Plane, PlanarGradient D e B ∧
  (∀ᶠ k in atTop, ZeroExtension (P k) B (aligned (K k) R)) ∧
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ,
      let f := fun k => height (F.bodies i k)
      let E := fun k => e ∘ frame (F.c i k) (F.v i k)
      let ν := fun k => residue e (B ((P k).missing 0))
        (F.c i k) (F.v i k) (aligned (K k) R) a c d
      (∀ᶠ k in atTop, ∀ᵐ p ∂(volume.prod volume).restrict (Ioc a c ×ˢ Ioc (0:ℝ) d),
        B ((P k).outerMode 0) (frame (F.c i k) (F.v i k) p) =
          X k p.1 p.2 • Side.turn (F.v i k) - Z k p.1 p.2 • F.v i k) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          TraceChart D f (fun k => ∫ y, (u k y)^2 ∂ν k) ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1

theorem GradientPatches.removed {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (h : GradientPatches hn hR F D b q) : RemovedPatches hn hR F D b q := by
  obtain ⟨e,he,hb,B,hB,hz,hh⟩ := h
  refine ⟨e,he,hb,?_⟩
  intro i a c ha hac hc
  obtain ⟨X,Z,ρ,hρ,hg,hm⟩ := hh i a c ha hac hc
  refine ⟨X,Z,ρ,hρ,hg,?_⟩
  intro d hd
  obtain ⟨hu,ht⟩ := hm d hd
  let ν := fun k => residue e (B ((P k).missing 0))
    (F.c i k) (F.v i k) (aligned (K k) R) a c d
  refine ⟨ν,?_,ht⟩
  filter_upwards [hu,hz,F.support i] with k hk hz' hs
  apply hB.panel hz' 0 he hs.2.1
  exact ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}


/-- Exterior identification uses weak gradients of zero extensions and
classical gradient coordinates on the outer side rectangles. -/
def GradientInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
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
      (∃ F : Frames n R (K ∘ ψ), GradientPatches hn hR F D b q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem GradientInputs.removed {hn : 3 ≤ n} {hR : Regular n R}
    (h : GradientInputs hn hR U g q) : RemovedInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF⟩,hsec⟩ := h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF.removed⟩,hsec⟩

theorem GradientInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : GradientInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.removed.hinge hq

end Polygon.Capacity
