import Polygon.CapacityBesselCartesian
import Polygon.CapacityBesselPair
import Polygon.CapacityBesselArc

/-! Planar sector energies, written with the Cartesian gradient,
imply the abstract corner energy hypothesis. -/

noncomputable section
namespace Polygon.Capacity
open Real Metric Set Filter MeasureTheory BesselSector
open scoped NNReal

def Bessel.Chart.energy (S : Bessel.Chart) (f : Plane → ℝ) (r θ : ℝ) :=
  r * ‖fderiv ℝ f (S.vertex + r • Bessel.ray (S.β + θ))‖^2

def PlanarArc (Q K : ℕ → Body) (E : ℕ → ℝ) (ν₀ : ℝ) : Prop :=
  ∃ (δ R : ℝ) (L : ℝ≥0), 0 < δ ∧ 0 < R ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ,
      ∃ (S : Bessel.Chart) (f : Plane → ℝ) (Λ : ℝ), S.vertex = v ∧ S.ρ = R ∧ S.ν ≤ ν₀ + η ∧
        S.Classical f Λ ∧ 0 ≤ Λ ∧ Λ*S.ρ^2 ≤ 1 ∧ S.Ground f δ L ∧
        ∀ h : ℝ, 0 < h → h ≤ S.ρ/2 → Disjoint (ball v h) (K i).pts →
          (∀ r ∈ Ioo 0 h, IntervalIntegrable (S.energy f r) volume 0 (π/S.ν)) ∧
          IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/S.ν), S.energy f r θ) volume 0 h ∧
          (∫ r in (0:ℝ)..h, ∫ θ in (0:ℝ)..(π/S.ν), S.energy f r θ) ≤ E i

theorem PlanarArc.bessel {Q K : ℕ → Body} {E : ℕ → ℝ} {ν₀ : ℝ}
    (H : PlanarArc Q K E ν₀) : BesselArc Q K E ν₀ := by
  obtain ⟨δ,R,L,hδ,hR,hh⟩ := H
  refine ⟨δ,R,L,hδ,hR,?_⟩
  intro η he
  filter_upwards [hh η he] with i hi v hv
  obtain ⟨S,f,Λ,_,hρ,hν,h,h₀,h₁,hp,hs⟩ := hi v hv
  let T := h.sector h₀ h₁
  refine ⟨T,hν,h.positive _ _ hp,?_⟩
  rw [← hρ]
  intro r hr hr' hd
  obtain ⟨ha,hb,hc⟩ := hs r hr hr' hd
  have eq (s : ℝ) (hs : s ∈ Ioo 0 r) :
      EqOn (S.energy f s) (T.energyDensity S.ρ s) (Ioo 0 (π/S.ν)) :=
    fun _ ht => (h.energy h₀ h₁ ⟨hs.1,by linarith [hs.2,S.radius_pos]⟩ ht).symm
  have eq' : EqOn (fun s => ∫ θ in (0:ℝ)..(π/S.ν), S.energy f s θ)
      (fun s => ∫ θ in (0:ℝ)..(π/S.ν), T.energyDensity S.ρ s θ) (Ioo 0 r) :=
    fun s hs => integral_eq T.width_pos.le (eq s hs)
  exact ⟨fun s hs => integrable_transfer T.width_pos.le (eq s hs) (ha s hs),
    integrable_transfer hr.le eq' hb, (integral_eq hr.le eq').symm.trans_le hc⟩

end Polygon.Capacity
