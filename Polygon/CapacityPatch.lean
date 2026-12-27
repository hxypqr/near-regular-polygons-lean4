import Polygon.CapacityPhysicalCut

/-! Side measurements using weak convergence only on continuous tests.
No condition on masses of individual interior points is imposed. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {μ : ProbabilityMeasure Ω}
    {f : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {η : Measure ℝ}
    {G : ℕ → ℝ → ℝ → ℝ} {a b : ℝ}

/-- A weighted patch is recorded by squared continuous tests supported
in the corresponding coordinate interval. The tests on the disk can
move with the chart. The identity involves physical energies and the
unscaled height of the cut. -/
structure Patch (D : Calculus C.inclusion Ω W) (μ : ProbabilityMeasure Ω)
    (f : ℕ → ℝ → ℝ) (η : Measure ℝ) (G : ℕ → ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  subset : ∀ᶠ i in atTop, stripEnergy (G i) (f i) a b ≤ (P i).energy 0
  tests : ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a b, χ x = 0) →
    ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)) (z : ℕ → ℝ),
      Tendsto u atTop (𝓝 t) ∧
      (∫ y, (t y)^2 ∂(μ : Measure Ω)) = (∫ x in Ioo (0:ℝ) 1, (χ x)^2 ∂η) ∧
      TraceTest D f z ∧
      ∀ᶠ i in atTop, (∫ y, (u i y)^2 ∂D.density ((P i).missing 0)) =
        (∫ x in a..b, (χ x)^2 * ∫ y in (0:ℝ)..f i x, G i x y) + z i

structure MeasuredSide (D : Calculus C.inclusion Ω W) (μ : ProbabilityMeasure Ω)
    (f : ℕ → ℝ → ℝ) (q : ℝ → ℝ) (η : Measure ℝ) : Prop where
  contact : Contact f
  thin : ∀ a b, 0 < a → a < b → b < 1 → TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)
  patches : ∀ a b, 0 < a → a < b → b < 1 →
    ∃ G, Side.Field G (fun x => q (fold x)) a b ∧ Patch D μ f η G a b

theorem MeasuredSide.graph (H : MeasuredSide D μ f q η) (hq : Hinge.Weight q)
    (he : ∀ i, 0 < (P i).energy 0) :
    Graph (normalized f (fun i => (P i).energy 0)) := by
  have hc := H.contact.normalize he
  refine ⟨?_,hc.touch⟩
  intro r hr hre
  have ha : 0 < edge-r := sub_pos.mpr hre
  have hb : edge+r < 1 := by unfold edge at hre ⊢; linarith
  have hab : edge-r < edge+r := by linarith
  obtain ⟨G,hG,hpatch⟩ := H.patches _ _ ha hab hb
  have hu := hpatch.subset.mono fun i hi => (div_le_one (he i)).mpr hi
  obtain ⟨M,hM⟩ := area_bound H.contact he ha hab hb hq hG (H.thin _ _ ha hab hb) hu
  refine ⟨M,?_⟩
  filter_upwards [hM,hc.interior _ hr hre,hc.compact ha hab hb] with i hi hconv hcont
  exact ⟨hconv.1,hconv.2,hcont.1.intervalIntegrable_of_Icc hab.le,hi⟩

lemma scaled_test (G : ℝ → ℝ → ℝ) (f χ : ℝ → ℝ) (E a b : ℝ) :
    (∫ x in a..b, (χ x)^2 * ∫ y in (0:ℝ)..f x, G x y) / E =
      ∫ x in a..b, Side.average G f x * ((χ x)^2 * (f x / E)) := by
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  have h := intervalIntegral.smul_integral_comp_mul_left (G x) (a := 0) (b := 1) (f x)
  rw [mul_zero,mul_one,smul_eq_mul] at h
  dsimp only
  rw [← h,Side.average]
  ring

end Polygon.Capacity
