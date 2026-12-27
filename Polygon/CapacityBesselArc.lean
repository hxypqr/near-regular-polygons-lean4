import Polygon.CapacityBesselSector
import Polygon.CapacityMidpointArc

/-! The corner energy hypothesis can be stated entirely in terms of
the original polar functions. The radial equations determine the
series, its arc coefficients and its gradients. -/

noncomputable section
namespace Polygon.Capacity
open Metric Filter MeasureTheory Real Set Arc BesselSector
open scoped NNReal

def BesselArc (Q K : ℕ → Body) (E : ℕ → ℝ) (ν₀ : ℝ) : Prop :=
  ∃ (δ R : ℝ) (L : ℝ≥0), 0 < δ ∧ 0 < R ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ,
      ∃ T : BesselSector, T.ν ≤ ν₀ + η ∧ PositiveArc T.trace δ L ∧
        ∀ h : ℝ, 0 < h → h ≤ R/2 → Disjoint (ball v h) (K i).pts →
          (∀ r ∈ Ioo 0 h, IntervalIntegrable (T.energyDensity R r) volume 0 (π/T.ν)) ∧
          IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/T.ν), T.energyDensity R r θ) volume 0 h ∧
          (∫ r in (0:ℝ)..h, ∫ θ in (0:ℝ)..(π/T.ν), T.energyDensity R r θ) ≤ E i

theorem BesselArc.midpoint {Q K : ℕ → Body} {E : ℕ → ℝ} {ν₀ : ℝ}
    (H : BesselArc Q K E ν₀) : MidpointArc Q K E ν₀ := by
  obtain ⟨δ,R,L,hδ,hR,hh⟩ := H
  refine ⟨δ,R,L,hδ,hR,?_⟩
  intro η he
  filter_upwards [hh η he] with i hi v hv
  obtain ⟨T,hν,hp,hs⟩ := hi v hv
  refine ⟨T.expansion,T.trace,hν,rfl,T.arc_matches,hp,?_⟩
  intro r hr hr' hd
  obtain ⟨ha,hb,hc⟩ := hs r hr hr' hd
  have eq (s : ℝ) (hs : s ∈ Ioo 0 r) :
      EqOn (T.energyDensity R s) (T.expansion.polarDensity R s) (Ioo 0 (π/T.ν)) :=
    fun _ ht => T.energy_eq hR ⟨hs.1,hs.2.trans_le hr'⟩ ht
  have eq' : EqOn (fun s => ∫ θ in (0:ℝ)..(π/T.ν), T.energyDensity R s θ)
      (fun s => ∫ θ in (0:ℝ)..(π/T.ν), T.expansion.polarDensity R s θ) (Ioo 0 r) :=
    fun s hs => integral_eq T.width_pos.le (eq s hs)
  exact ⟨fun s hs => integrable_transfer T.width_pos.le (eq s hs) (ha s hs),
    integrable_transfer hr.le eq' hb, (integral_eq hr.le eq').symm.trans_le hc⟩

end Polygon.Capacity
