import Polygon.BridgeExits

/-! Pinned excursion comparison for the four-time test in §9. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {a : ℝ}

def midValue (b : Curve) := -(b middle)
def residual (a : ℝ) (b : Curve) (Z : C(Time,E)) :=
  left a b (radius Z) - midValue b • weight

/-- Path data and the independence and distribution of the midpoint. -/
structure Excursion (μ : Measure Ω) (a : ℝ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : Ω → Curve
  Z : Ω → C(Time,E)
  pinned : ∀ ω t, weight t ≤ 0 → b ω t = 0 ∧ Z ω t = 0
  measurable : Measurable b
  remMeas : Measurable (fun ω => residual a (b ω) (Z ω))
  independent : IndepFun (fun ω => residual a (b ω) (Z ω)) (fun ω => midValue (b ω)) μ
  small : ∀ d : ℝ, 0 < d → 0 < μ.real {ω | ‖residual a (b ω) (Z ω)‖ < d}
  midpoint : ∀ l u : ℝ, l ≤ u → μ.real ((fun ω => midValue (b ω)) ⁻¹' Ioc l u) =
      sqrt (2/π)*(∫ s in l..u, exp (-2*s^2))
  upper : ClosedUpper μ b Z

namespace Excursion
variable (D : Excursion μ a E)

def X (ω : Ω) := peak (left a (D.b ω) (radius (D.Z ω)))

lemma zero (ω : Ω) : D.b ω start = 0 ∧ D.Z ω start = 0 :=
  D.pinned ω start (by simp [weight,start])

lemma pinned_rem (ω : Ω) : Pinned (residual a (D.b ω) (D.Z ω)) := by
  intro t ht
  obtain ⟨hb,hZ⟩ := D.pinned ω t ht
  have hw : weight t = 0 := le_antisymm ht
    (mul_nonneg (by norm_num) (le_min t.property.1 (sub_nonneg.mpr t.property.2)))
  simp [residual,left,hb,hw,radius,hZ]

lemma X_nonneg (ω : Ω) : 0 ≤ D.X ω := by
  have h := (attained (left a (D.b ω) (radius (D.Z ω)))).2 (mem_range_self start)
  have he : left a (D.b ω) (radius (D.Z ω)) start = 0 := by
    simp [left,radius,(D.zero ω).1,(D.zero ω).2]
  exact he.symm.trans_le h

lemma mid_meas : Measurable (fun ω => midValue (D.b ω)) :=
  (continuous_neg.comp (show Continuous (fun f : Curve => f middle) by fun_prop)).measurable.comp D.measurable

lemma peak_repr (ω : Ω) :
    value (residual a (D.b ω) (D.Z ω)) (midValue (D.b ω)) = D.X ω := by
  rw [value,residual,sub_add_cancel]
  rfl

lemma X_meas : Measurable D.X := by
  have h := continuous_value.measurable.comp (D.remMeas.prodMk D.mid_meas)
  simp only [Function.comp_def,D.peak_repr] at h
  exact h

theorem peakData : PeakData μ D.X := by
  have h := data D.independent D.small D.midpoint
  simp only [D.peak_repr] at h
  exact h

variable [IsProbabilityMeasure μ]
theorem exits_limit {Y : ℝ → Ω → Curve} (hY : ∀ ε, Measurable (Y ε))
    (hy : ∀ ε, 0 < ε → ∀ ω, dist (Y ε ω) (radius (D.Z ω)) ≤ ε)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ε => tail μ (fun ω => peak (left a (D.b ω) (Y ε ω))) z)
      (𝓝[>] (0:ℝ)) (𝓝 (tail μ D.X z)) := by
  have hm (ε : ℝ) : Measurable (fun ω => left a (D.b ω) (Y ε ω)) :=
    D.measurable.neg.sub ((measurable_const (a := a)).smul (hY ε))
  have hl := peak_exit D.remMeas D.mid_meas D.independent D.pinned_rem D.midpoint
    hm (C := |a|) (by
      intro ε he ω
      rw [residual,sub_add_cancel]
      exact (left_dist _ _ _ _).trans (mul_le_mul_of_nonneg_left (hy _ he _) (abs_nonneg _))) hz
  simp only [D.peak_repr] at hl
  exact hl

end Excursion
end Polygon.Hinge.Tent
