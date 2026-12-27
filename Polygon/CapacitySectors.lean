import Polygon.CapacityCorner

/-! Uniform sector inputs suffice for every exponent strictly above
twice the limiting corner exponent. -/
noncomputable section
namespace Polygon.Capacity
open Metric Filter MeasureTheory Real

def CornerData (Q K : ℕ → Body) (E : ℕ → ℝ) (ν₀ : ℝ) : Prop :=
  ∃ c M ρ : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 < ρ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ,
      ∃ ν : ℝ, 1 ≤ ν ∧ ν ≤ ν₀ + η ∧ ∃ F : Corner ν c M ρ,
        ∀ h : ℝ, 0 < h → h ≤ ρ → Disjoint (ball v h) (K i).pts →
          (∀ r ∈ Set.Ioo 0 h, IntervalIntegrable (F.density r) volume 0 (π/ν)) ∧
          IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/ν), F.density r θ) volume 0 h ∧
          F.energy h ≤ E i

theorem CornerData.sectors {Q K : ℕ → Body} {E : ℕ → ℝ} {ν₀ p : ℝ}
    (hd : CornerData Q K E ν₀) (hν₀ : 0 < ν₀) (hp : 2*ν₀ < p) :
    Sectors Q K E p := by
  obtain ⟨c,M,ρ,hc,hm,hr,h⟩ := hd
  let s := min 1 (min ρ ((c/4)/(M+1)))
  have hs : 0 < s := by unfold s; positivity
  have hp' : 0 < p := by linarith
  refine ⟨π/p*(c/2)^2,s,by positivity,hs,min_le_left _ _,?_⟩
  filter_upwards [h (p/2-ν₀) (by linarith)] with i hi v hv
  obtain ⟨ν,hν,hν',F,hF⟩ := hi v hv
  have hνp : 2*ν ≤ p := by linarith
  refine ⟨ν,by linarith,hνp,?_⟩
  intro r hr' hrs hball
  have hh := le_min_iff.mp (le_min_iff.mp hrs).2
  have hm' : M*r ≤ c/4 := by
    have h' := (le_div_iff₀ (by positivity : 0 < M+1)).mp hh.2
    nlinarith
  obtain ⟨hi',ho,he⟩ := hF r hr' hh.1 hball
  exact (F.lower hν hνp hc hm hr' hh.1 hm' hi' ho).trans he

end Polygon.Capacity
