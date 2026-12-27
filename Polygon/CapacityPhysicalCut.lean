import Polygon.CapacityGraphCut
import Polygon.CapacityPhysical
import Polygon.CapacityDecay

/-! The boundary classification using only the unscaled cut graphs,
local fields and local harmonic tests on the moving domains. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {μ : Measure Y}

def PhysicalCut (D : Calculus C.inclusion Ω W) (n : ℕ) (s : Y → ℝ)
    (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ (ν : Measure Y) (γ : Fin n → ℝ → Y) (η : Fin n → Measure ℝ)
      (f : Fin n → ℕ → ℝ → ℝ),
    (∀ᵐ y ∂ν, s y = 0) ∧ (∀ i, Measurable (γ i)) ∧
    (∀ i, ∀ x ∈ Ioo (0:ℝ) 1, s (γ i x) = fold x) ∧
    (∀ i, PhysicalSide D (f i) q (η i)) ∧
    μ = ν + ∑ i, ((η i).restrict (Ioo 0 1)).map (γ i)

theorem PhysicalCut.graphs (h : PhysicalCut D n s q μ)
    (hq : Hinge.Weight q) (he : ∀ i, 0 < (P i).energy 0)
    {Λ : ℝ} (hΛ : Tendsto (fun i => x i 0) atTop (𝓝 Λ)) : GraphCut n s q μ := by
  obtain ⟨ν,γ,η,f,hν,hγ,hfold,hf,heq⟩ := h
  have hzero := C.energy_zero (hΛ.abs.eventually_le_const (lt_add_one _))
  exact ⟨ν,γ,η,(fun i => normalized (f i) (fun j => (P j).energy 0)),hν,hγ,hfold,
    fun i => (hf i).contact.normalize he,fun i => (hf i).identify hq he hzero,heq⟩

end Polygon.Capacity
