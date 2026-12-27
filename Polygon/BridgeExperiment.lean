import Polygon.Excursion

/-! Two adjacent exits, a reflected bridge and the remaining exit event. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real ProbabilityTheory

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {a s h H : ℝ}

structure Experiment (D : Excursion μ a E) (h s H : ℝ) where
  Y : ℝ → Ω → Curve
  meas : ∀ ε, Measurable (Y ε)
  nonneg : ∀ ε, 0 < ε → ∀ ω t, 0 ≤ Y ε ω t
  coupling : ∀ ε, 0 < ε → ∀ ω, dist (Y ε ω) (radius (D.Z ω)) ≤ ε
  reflect : Ω → Ω
  preserves : MeasurePreserving reflect μ μ
  flip : ∀ ω, D.b (reflect ω) = - D.b ω
  even : ∀ ε ω, Y ε (reflect ω) = Y ε ω
  inside : ℝ → Set Ω
  meas_inside : ∀ ε, 0 < ε → MeasurableSet (inside ε)
  survival : Tendsto (fun ε => μ.real (inside ε)) (𝓝[>] (0:ℝ)) (𝓝 H)
  adjacent : ∀ ε, 0 < ε → ∀ ω ∈ inside ε, ∀ u : Time,
    -a * (h*Y ε ω u) < s + h*D.b ω u ∧ s + h*D.b ω u < 1 + a*(h*Y ε ω u)
  remote : ∀ ε, 0 < ε → ∀ ω ∉ inside ε,
    (∀ u : Time, -a * (h*Y ε ω u) < s + h*D.b ω u ∧
      s + h*D.b ω u < 1 + a*(h*Y ε ω u)) →
    ∃ u, 1 ≤ (h*D.b ω u)^2 + (h*Y ε ω u)^2

namespace Experiment
variable {D : Excursion μ a E} (M : Experiment D h s H)

def L (ε : ℝ) := {ω | s/h ≤ peak (left a (D.b ω) (M.Y ε ω))}
def R (ε : ℝ) := {ω | (1-s)/h ≤ peak (right a (D.b ω) (M.Y ε ω))}

lemma reflected (ε : ℝ) : M.R ε = M.reflect ⁻¹'
    {ω | (1-s)/h ≤ peak (left a (D.b ω) (M.Y ε ω))} := by
  ext ω
  simp [R,left,right,M.flip,M.even]

lemma meas_R (ε : ℝ) : MeasurableSet (M.R ε) := by
  rw [M.reflected]
  exact M.preserves.measurable (measurableSet_le measurable_const
    (continuous_peak.measurable.comp (D.measurable.neg.sub ((measurable_const (a := a)).smul (M.meas ε)))))


lemma neighboring (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    M.L ε ∪ M.R ε ⊆ (M.inside ε)ᶜ := by
  intro ω hw hω
  rcases hw with hl|hr
  · obtain ⟨t,ht⟩ := (attained (left a (D.b ω) (M.Y ε ω))).1
    change s/h ≤ peak (left a (D.b ω) (M.Y ε ω)) at hl
    change -(D.b ω t) - a * M.Y ε ω t = _ at ht
    rw [← ht,div_le_iff₀ hh] at hl
    linarith only [hl,(M.adjacent ε he ω hω t).1]
  · obtain ⟨t,ht⟩ := (attained (right a (D.b ω) (M.Y ε ω))).1
    change (1-s)/h ≤ peak (right a (D.b ω) (M.Y ε ω)) at hr
    change D.b ω t - a * M.Y ε ω t = _ at ht
    rw [← ht,div_le_iff₀ hh] at hr
    linarith only [hr,(M.adjacent ε he ω hω t).2]

lemma other (hh : 0 < h) {ε : ℝ} (he : 0 < ε) (hε : h*ε ≤ 0.05) :
    (M.inside ε)ᶜ ⊆ M.L ε ∪ M.R ε ∪ {ω | (h • D.b ω,h • D.Z ω) ∈ Large E} := by
  intro ω hω
  by_cases hs : ω ∈ M.L ε ∪ M.R ε
  · exact Or.inl hs
  rw [mem_union,not_or] at hs
  have hl : peak (left a (D.b ω) (M.Y ε ω)) < s/h := lt_of_not_ge hs.1
  have hr : peak (right a (D.b ω) (M.Y ε ω)) < (1-s)/h := lt_of_not_ge hs.2
  have ha (u : Time) := (attained (left a (D.b ω) (M.Y ε ω))).2 (mem_range_self u)
  have hb (u : Time) := (attained (right a (D.b ω) (M.Y ε ω))).2 (mem_range_self u)
  have adj (u : Time) : -a * (h*M.Y ε ω u) < s + h*D.b ω u ∧ s + h*D.b ω u < 1 + a*(h*M.Y ε ω u) := by
    have h₁ := (lt_div_iff₀ hh).mp ((ha u).trans_lt hl)
    have h₂ := (lt_div_iff₀ hh).mp ((hb u).trans_lt hr)
    change (-D.b ω u - a*M.Y ε ω u) * h < s at h₁
    change (D.b ω u - a*M.Y ε ω u) * h < 1-s at h₂
    constructor <;> linarith only [h₁,h₂]
  obtain ⟨u,hu⟩ := M.remote ε he ω hω adj
  exact Or.inr (remote_large hh hε (D.zero ω).1 (M.coupling ε he ω)
    (M.nonneg ε he ω) u hu)

variable [IsProbabilityMeasure μ]

lemma right_limit (hh : 0 < h) (hs : s < 1) :
    Tendsto (fun ε => μ.real (M.R ε)) (𝓝[>] (0:ℝ)) (𝓝 (tail μ D.X ((1-s)/h))) := by
  apply (D.exits_limit M.meas M.coupling (div_pos (sub_pos.mpr hs) hh)).congr
  intro ε
  rw [M.reflected,tail,Measure.real_def,Measure.real_def,M.preserves.measure_preimage]
  exact (measurableSet_le measurable_const
    (continuous_peak.measurable.comp (D.measurable.neg.sub
      ((measurable_const (a := a)).smul (M.meas ε))))).nullMeasurableSet

end Experiment
end Polygon.Hinge.Tent
