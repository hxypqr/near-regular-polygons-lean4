import Polygon.CapacityProfile

/-! The geometric exponent from a moving family of Fourier–Bessel
expansions. The sector integrals use the actual derivatives of the
sector functions, including the angular scale factor. -/
noncomputable section
namespace Polygon.Capacity
open Metric Filter Real MeasureTheory

def Expansion.polarDensity (S : Expansion) (R r θ : ℝ) :=
  r * ‖S.polar R r θ‖^2

/-- Sector expansions with uniformly bounded coefficients and a
positive first coefficient. R is the fixed radius used to scale the
Bessel argument. The final inequality is restriction of the energy
integral to a removed sector, in polar coordinates. -/
def FourierData (Q K : ℕ → Body) (E : ℕ → ℝ) (ν₀ : ℝ) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < R ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ,
      ∃ S : Expansion, S.ν ≤ ν₀ + η ∧ c ≤ S.coeff 1 ∧ (∀ j, |S.coeff j| ≤ C) ∧
      ∀ h : ℝ, 0 < h → h ≤ R/2 → Disjoint (ball v h) (K i).pts →
        (∀ r ∈ Set.Ioo 0 h, IntervalIntegrable (S.polarDensity R r) volume 0 (π/S.ν)) ∧
        IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/S.ν), S.polarDensity R r θ) volume 0 h ∧
        (∫ r in (0:ℝ)..h, ∫ θ in (0:ℝ)..(π/S.ν), S.polarDensity R r θ) ≤ E i

variable {Q K : ℕ → Body} {E : ℕ → ℝ} {ν₀ p : ℝ}

theorem FourierData.cornerData (h : FourierData Q K E ν₀) : CornerData Q K E ν₀ := by
  obtain ⟨c,C,R,hc,hC,hR,h⟩ := h
  refine ⟨c,Expansion.modulus R C,R/2,hc,Expansion.modulus_nonneg hR hC,by positivity,?_⟩
  intro η he
  filter_upwards [h η he] with i hi v hv
  obtain ⟨S,hs,h₁,hcoeff,harea⟩ := hi v hv
  exact ⟨S.ν,S.low,hs,S.corner hR hcoeff h₁,harea⟩

theorem FourierData.sectors (h : FourierData Q K E ν₀) (hν₀ : 0 < ν₀) (hp : 2*ν₀ < p) :
    Sectors Q K E p := h.cornerData.sectors hν₀ hp

end Polygon.Capacity
