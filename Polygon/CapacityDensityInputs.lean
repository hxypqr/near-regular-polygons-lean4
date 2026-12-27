import Polygon.CapacityPanelIdentity
import Polygon.CapacityCanonical

/-! A coordinate measure identity suffices. The weighted integral
identities and the upper bound by the total energy are consequences. -/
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


/-- The ambient law splits into the gradient density pushed from the
actual removed strip and the remaining nonnegative measure ν. -/
def DensityPatches (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (D : Calculus C.inclusion Ω W) (b : Boundary R → Ω) (q : ℝ → ℝ) : Prop :=
  ∃ e : Plane → Ω, Measurable e ∧ (∀ y : Boundary R, e y.val = b y) ∧
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ν : ℕ → Measure Ω),
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      let f := fun k => height (F.bodies i k)
      let G := fun k => squared 1 (X k) (Z k)
      let E := fun k => e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, D.density ((P k).missing 0) = panel (E k) (G k) (f k) a c + ν k) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          TraceChart D f (fun k => ∫ y, (u k y)^2 ∂ν k) ∧
          ∀ᶠ k in atTop, ∀ p ∈ region (f k) a c, u k (E k p) = χ p.1

theorem DensityPatches.framePatches {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (h : DensityPatches hn hR F D b q) : FramePatches hn hR F D b q := by
  obtain ⟨e,he,_,hh⟩ := h
  intro i a c ha hac hc
  obtain ⟨X,Z,ν,hg,hl,ht⟩ := hh i a c ha hac hc
  let f := fun k => height (F.bodies i k)
  let G := fun k => squared 1 (X k) (Z k)
  let E := fun k => e ∘ frame (F.c i k) (F.v i k)
  have hm : ∀ᶠ k in atTop, Panel D ((P k).missing 0) (E k) (ν k) (G k) (f k) a c := by
    filter_upwards [hl] with k hk
    exact ⟨he.comp (frame_cont ..).measurable,fun _ _ => by unfold G squared; positivity,hk⟩
  have hf := (F.contacts i).compact ha hac hc
  refine ⟨fun _ => 1,X,Z,hg,?_,?_⟩
  · filter_upwards [hm,hf,hg.field.cont] with k hk hfk hgk
    exact hk.bound hac.le hfk.1 hfk.2 hgk
  intro χ hχ hs
  obtain ⟨t,u,hu,hb,hT,heq⟩ := ht χ hχ hs
  refine ⟨t,u,_,hu,hb,hT,?_⟩
  filter_upwards [hm,hf,hg.field.cont,heq] with k hk hfk hgk heq'
  exact hk.test hac.le hfk.1 hfk.2 hgk (u := u k) heq'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}


/-- The projection model with the strip contribution supplied only at
the level of the raw physical gradient density. -/
def DensityInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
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
      (∃ F : Frames n R (K ∘ ψ), DensityPatches hn hR F D b q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem DensityInputs.frame {hn : 3 ≤ n} {hR : Regular n R}
    (h : DensityInputs hn hR U g q) : FrameInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF⟩,hsec⟩ := h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    ⟨F,hF.framePatches⟩,hsec⟩

theorem DensityInputs.hinge {hn : 3 ≤ n} {hR : Regular n R}
    (h : DensityInputs hn hR U g q) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) := h.frame.hinge hq

end Polygon.Capacity
