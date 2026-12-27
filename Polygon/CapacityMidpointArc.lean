import Polygon.CapacityArcMidpoint

/-! The uniform reference-arc estimates obtained from the midpoint
criterion are valid simultaneously at every moving vertex. -/
noncomputable section
namespace Polygon.Capacity
open Metric Filter MeasureTheory Real Arc
open scoped NNReal

def MidpointArc (Q K : ℕ → Body) (E : ℕ → ℝ) (ν₀ : ℝ) : Prop :=
  ∃ (δ R : ℝ) (L : ℝ≥0), 0 < δ ∧ 0 < R ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ,
      ∃ (S : Expansion) (f : ℝ → ℝ), S.ν ≤ ν₀ + η ∧ S.coeff 0 = 0 ∧
        Arc.Matches S.arcCoeff f ∧
        PositiveArc f δ L ∧
        ∀ h : ℝ, 0 < h → h ≤ R/2 → Disjoint (ball v h) (K i).pts →
          (∀ r ∈ Set.Ioo 0 h, IntervalIntegrable (S.polarDensity R r) volume 0 (π/S.ν)) ∧
          IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/S.ν), S.polarDensity R r θ) volume 0 h ∧
          (∫ r in (0:ℝ)..h, ∫ θ in (0:ℝ)..(π/S.ν), S.polarDensity R r θ) ≤ E i

theorem MidpointArc.arc {Q K : ℕ → Body} {E : ℕ → ℝ} {ν₀ : ℝ}
    (H : MidpointArc Q K E ν₀) : ArcData Q K E ν₀ := by
  obtain ⟨δ,R,L,hδ,hR,hh⟩ := H
  obtain ⟨ha,hab,hb⟩ := width_pos hδ L
  refine ⟨_,_,δ/2,L*π,R,ha,hab,hb,half_pos hδ,by positivity,hR,?_⟩
  intro η he
  filter_upwards [hh η he] with i hi v hv
  obtain ⟨S,f,hS,hz,hm,hf,hs⟩ := hi v hv
  exact ⟨S,f,hS,hz,hm,fun t ht => ⟨hf.nonneg t ht,hf.upper t ht⟩,hf.lower hδ,hs⟩

end Polygon.Capacity
