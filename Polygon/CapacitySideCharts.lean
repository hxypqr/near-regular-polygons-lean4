import Polygon.CapacityLayout
import Polygon.CapacityMeasured
import Polygon.CapacitySections
import Polygon.CapacityGradient
import Polygon.CapacityTraceChart

/-! Local coordinate data independent of the weak limit. The strip
energy is written using the actual gradient components on each side,
and the test extension uses a product formula in side coordinates. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {b : Y → Ω}

/-- All the moving bodies and tests in a single side coordinate
system. No limiting law or normalized area appears in these inputs. -/
structure SideCharts (D : Calculus C.inclusion Ω W) (b : Y → Ω)
    (n : ℕ) (s : Y → ℝ) (q : ℝ → ℝ) where
  layout : Layout n s
  bodies : Fin n → ℕ → Set (ℝ × ℝ)
  sections : ∀ i, Sections (bodies i)
  patch : ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (J : ℕ → ℝ) (X Z : ℕ → ℝ → ℝ → ℝ),
      Gradients J X Z (fun x => q (fold x)) a c ∧
      let f := fun k => height (bodies i k)
      let G := fun k => squared (J k) (X k) (Z k)
      (∀ᶠ k in atTop, stripEnergy (G k) (f k) a c ≤ (P k).energy 0) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)) (z : ℕ → ℝ),
          Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (b y) = (layout.sides i).indicator (χ ∘ layout.coord i) y) ∧
          TraceChart D f z ∧
          ∀ᶠ k in atTop, (∫ y, (u k y)^2 ∂D.density ((P k).missing 0)) =
            (∫ x in a..c, (χ x)^2 * ∫ y in (0:ℝ)..f k x, G k x y) + z k

theorem SideCharts.measured (S : SideCharts D b n s q) (hb : MeasurableEmbedding b)
    {μ : ProbabilityMeasure Ω} (hs : ∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) :
    MeasuredCut D μ b n s q := by
  let ν := (μ : Measure Ω).comap b
  let L := S.layout
  refine ⟨L.vertex ν,L.γ,L.law ν,fun i k => height (S.bodies i k),L.zero ν,
    L.parametrization,L.folds,?_,L.decompose ν⟩
  intro i
  have h := S.sections i
  refine ⟨h.contact,fun _ _ ha hac hc => h.thin ha hac hc,?_⟩
  intro a c ha hac hc
  obtain ⟨J,X,Z,hG,hsub,ht⟩ := S.patch i a c ha hac hc
  refine ⟨_,hG.field,hsub,?_⟩
  intro χ hχ hχ'
  obtain ⟨t,u,z,hu,hbdy,hT,hi⟩ := ht χ hχ hχ'
  refine ⟨t,u,z,hu,L.test hb hs i hχ (t := t) hbdy,?_,hi⟩
  exact hT.test h.contact (fun _ _ h₁ h₂ h₃ => h.thin h₁ h₂ h₃)

end Polygon.Capacity
