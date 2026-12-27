import Polygon.CapacityTraceBound

/-! Concluding the sector estimate with geometric hypotheses on the
arc trace in place of separate estimates on every coefficient. -/
noncomputable section
namespace Polygon.Capacity
open Metric Filter MeasureTheory Real

/-- Traces are normalized by dividing by R^ν on the reference arc.
The zeroth coefficient is unused and is set to zero. -/
def ArcData (Q K : ℕ → Body) (E : ℕ → ℝ) (ν₀ : ℝ) : Prop :=
  ∃ a b δ M R : ℝ, 0 < a ∧ a < b ∧ b < π ∧ 0 < δ ∧ 0 ≤ M ∧ 0 < R ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ,
      ∃ (S : Expansion) (f : ℝ → ℝ), S.ν ≤ ν₀ + η ∧ S.coeff 0 = 0 ∧
        Arc.Matches S.arcCoeff f ∧
        (∀ t ∈ Set.Icc 0 π, 0 ≤ f t ∧ f t ≤ M) ∧ (∀ t ∈ Set.Icc a b, δ ≤ f t) ∧
        ∀ h : ℝ, 0 < h → h ≤ R/2 → Disjoint (ball v h) (K i).pts →
          (∀ r ∈ Set.Ioo 0 h, IntervalIntegrable (S.polarDensity R r) volume 0 (π/S.ν)) ∧
          IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/S.ν), S.polarDensity R r θ) volume 0 h ∧
          (∫ r in (0:ℝ)..h, ∫ θ in (0:ℝ)..(π/S.ν), S.polarDensity R r θ) ≤ E i

variable {Q K : ℕ → Body} {E : ℕ → ℝ} {ν₀ p : ℝ}

theorem ArcData.fourier (h : ArcData Q K E ν₀) : FourierData Q K E ν₀ := by
  obtain ⟨a,b,δ,M,R,ha,hab,hb,hd,hM,hR,h⟩ := h
  refine ⟨_,3*M,R,div_pos (Arc.moment_pos ha hab hb hd) pi_pos,by positivity,hR,?_⟩
  intro η he
  filter_upwards [h η he] with i hi v hv
  obtain ⟨S,f,hs,h₀,hm,hf,hl,harea⟩ := hi v hv
  refine ⟨S,hs,S.first_coefficient hm (fun t ht => (hf t ht).1) ha hab hb hd hl,?_,harea⟩
  intro j
  cases j with
  | zero => rw [h₀,abs_zero]; positivity
  | succ n =>
    apply S.coefficients hm _ n
    intro t ht
    rw [abs_of_nonneg (hf t ht).1]
    exact (hf t ht).2

theorem ArcData.sectors (h : ArcData Q K E ν₀) (hν₀ : 0 < ν₀) (hp : 2*ν₀ < p) :
    Sectors Q K E p := h.fourier.sectors hν₀ hp

end Polygon.Capacity
