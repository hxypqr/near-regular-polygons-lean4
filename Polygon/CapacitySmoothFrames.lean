import Polygon.CapacitySmoothCut
import Polygon.CapacityCanonical

/-! Smooth side tests provide the graph law after taking any
subsequence along which the full normalized energy laws converge. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters
open scoped Topology ContDiff

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ} {R : Body} {K : ℕ → Body}
    {b : Boundary R → Ω}

/-- Local analytic data in the prescribed side frames. The graph in
the two integrals is the actual lower section of the aligned body. -/
def SmoothFrames (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (D : Calculus C.inclusion Ω W) (b : Boundary R → Ω) (q : ℝ → ℝ) : Prop :=
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (J : ℕ → ℝ) (X Z : ℕ → ℝ → ℝ → ℝ),
      Gradients J X Z (fun x => q (fold x)) a c ∧
      let f := fun k => height (F.bodies i k)
      let G := fun k => squared (J k) (X k) (Z k)
      (∀ᶠ k in atTop, stripEnergy (G k) (f k) a c ≤ (P k).energy 0) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a c →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)) (z : ℕ → ℝ),
          Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          TraceChart D f z ∧
          ∀ᶠ k in atTop, (∫ y, (u k y)^2 ∂D.density ((P k).missing 0)) =
            (∫ x in a..c, (χ x)^2 * ∫ y in (0:ℝ)..f k x, G k x y) + z k

theorem SmoothFrames.measured {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (S : SmoothFrames hn hR F D b q) (hb : MeasurableEmbedding b)
    {μ : ProbabilityMeasure Ω} (hs : ∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) :
    SmoothCut D μ b n (fun p => radial n p.val) q := by
  let ν := (μ : Measure Ω).comap b
  let L := Side.layout hn hR
  refine ⟨L.vertex ν,L.γ,L.law ν,fun i k => height (F.bodies i k),L.zero ν,
    L.parametrization,L.folds,?_,L.decompose ν⟩
  intro i
  have h := F.sections i
  refine ⟨h.contact,fun _ _ ha hac hc => h.thin ha hac hc,?_⟩
  intro a c ha hac hc
  obtain ⟨J,X,Z,hG,hsub,ht⟩ := S i a c ha hac hc
  refine ⟨_,hG.field,hsub,?_⟩
  intro χ hχ hχ'
  obtain ⟨t,u,z,hu,hbdy,hT,hi⟩ := ht χ hχ hχ'
  refine ⟨t,u,z,hu,L.test hb hs i hχ.continuous (t := t) hbdy,?_,hi⟩
  exact hT.test h.contact (fun _ _ h₁ h₂ h₃ => h.thin h₁ h₂ h₃)

end Polygon.Capacity
