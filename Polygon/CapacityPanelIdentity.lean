import Polygon.CapacityPanel
import Polygon.CapacityCalculus

/-! The physical strip bound and weighted decomposition follow from
the measure decomposition by restriction to the two regions. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Side Set
open scoped Topology ENNReal

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : V →L[ℝ] H} {D : Calculus ι Ω W} {w : V} {e : ℝ × ℝ → Ω}
    {ν : Measure Ω} {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a b : ℝ}

structure Panel (D : Calculus ι Ω W) (w : V) (e : ℝ × ℝ → Ω)
    (ν : Measure Ω) (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  meas : Measurable e
  nonneg : ∀ p ∈ region f a b, 0 ≤ G p.1 p.2
  law : D.density w = panel e G f a b + ν

theorem Panel.test (h : Panel D w e ν G f a b) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hG : Continuous (Function.uncurry G)) {u : C(Ω,ℝ)} {χ : ℝ → ℝ}
    (hu : ∀ p ∈ region f a b, u (e p) = χ p.1) :
    (∫ y, (u y)^2 ∂D.density w) =
      (∫ x in a..b, (χ x)^2 * ∫ y in (0:ℝ)..f x, G x y) + ∫ y, (u y)^2 ∂ν := by
  have hm : IsFiniteMeasure (D.density w) := ⟨by rw [D.mass]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun y => (u y)^2) (D.density w) :=
    (u.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h.law] at hi ⊢
  have hi₁ := hi.mono_measure (Measure.le_add_right le_rfl)
  have hi₂ := hi.mono_measure (Measure.le_add_left le_rfl)
  rw [integral_add_measure hi₁ hi₂,panel_eval hab hf hn hG h.nonneg h.meas hi₁ hu]

theorem Panel.bound (h : Panel D w e ν G f a b) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hG : Continuous (Function.uncurry G)) : stripEnergy G f a b ≤ ‖w‖^2 := by
  have ht := h.test hab hf hn hG (u := 1) (χ := fun _ => 1) (fun _ _ => rfl)
  simp only [ContinuousMap.one_apply,one_pow,one_mul,integral_const,smul_eq_mul,mul_one,
    Measure.real,D.mass,ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  rw [ht]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

end Polygon.Capacity
