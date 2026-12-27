import Polygon.CapacityVertical
import Polygon.CapacityWeights
import Polygon.CapacityNormalize

/-! The normalized energy of a shrinking strip gives exactly the
weighted areas required by the compactness argument. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter
open scoped Topology

variable {E : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {G : ℕ → ℝ → ℝ → ℝ}
    {q : ℝ → ℝ} {a b m : ℝ}

lemma weight_inside (hq : Hinge.Weight q) (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (fun x => q (fold x)) (Icc a b) ∧ ∀ x ∈ Icc a b, 0 < q (fold x) := by
  have hs := Icc_subset_Ioo ha hb
  refine ⟨hq.cont.comp fold_cont.continuousOn
    (fun _ hx => Ioc_subset_Icc_self (fold_interior (hs hx))),fun x hx => ?_⟩
  exact hq.pos _ (fold_interior (hs hx)).1 (fold_interior (hs hx)).2

theorem area_limit (hc : Contact f) (he : ∀ i, 0 < E i)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hq : Hinge.Weight q) (hG : Field G (fun x => q (fold x)) a b)
    (hf : TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b))
    (ht : Tendsto (fun i => stripEnergy (G i) (f i) a b / E i) atTop (𝓝 m)) :
    Tendsto (fun i => ∫ x in a..b, q (fold x) * normalized f E i x) atTop (𝓝 m) := by
  have h₁ := hc.compact ha hab hb
  have h₂ := (hc.normalize he).compact ha hab hb
  have hw := hG.limit (h₁.mono fun _ hi => hi.2) hf
  have hcont : ∀ᶠ i in atTop, ContinuousOn (average (G i) (f i)) (Icc a b) :=
    (hG.cont.and h₁).mono fun _ hi => average_cont hi.1 hi.2.1
  obtain ⟨hqc,hqp⟩ := weight_inside hq ha hb
  simp_rw [strip_eq] at ht
  exact weights_limit hab.le h₂ hcont hqc hqp hw ht

theorem area_bound (hc : Contact f) (he : ∀ i, 0 < E i)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hq : Hinge.Weight q) (hG : Field G (fun x => q (fold x)) a b)
    (hf : TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b))
    (ht : ∀ᶠ i in atTop, stripEnergy (G i) (f i) a b / E i ≤ m) :
    ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in a..b, normalized f E i x) ≤ C := by
  have h₁ := hc.compact ha hab hb
  have h₂ := (hc.normalize he).compact ha hab hb
  have hw := hG.limit (h₁.mono fun _ hi => hi.2) hf
  obtain ⟨hqc,hqp⟩ := weight_inside hq ha hb
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hqc
  have hp := half_pos (hqp _ hy)
  refine ⟨m/(q (fold y)/2),?_⟩
  filter_upwards [h₁,h₂,hG.cont,ht,Metric.tendstoUniformlyOn_iff.mp hw _ hp]
    with i hi hj hiG ht' hw'
  rw [le_div_iff₀' hp,← intervalIntegral.integral_const_mul]
  rw [strip_eq] at ht'
  have hc' := (average_cont hiG hi.1).mul hj.1
  refine le_trans (intervalIntegral.integral_mono_on hab.le
    ((hj.1.intervalIntegrable_of_Icc hab.le).const_mul _)
    (hc'.intervalIntegrable_of_Icc hab.le) ?_) ht'
  intro x hx
  have hl : q (fold y) ≤ q (fold x) := hmin hx
  have hd := hw' x hx
  rw [Real.dist_eq,abs_lt] at hd
  exact mul_le_mul_of_nonneg_right (by linarith) (hj.2 x hx)

end Polygon.Capacity.Side
