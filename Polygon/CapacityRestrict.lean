import Polygon.CapacitySupport

/-! Restriction of a limiting energy law to its supporting set. -/
noncomputable section
namespace Polygon.Capacity.Localization
open MeasureTheory Filter Set
open scoped Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : ℕ → ℕ → ℝ}
    {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {Y Ω T : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure Y} {g : ℕ → Y → ℝ} (L : Localization C g μ Ω T)

def pull {Z : Type*} [MeasurableSpace Z] {b : Z → Y} (hb : MeasurableEmbedding b)
    (ha : ∀ᵐ a ∂μ, a ∈ range b) :
    Localization C (fun j a => g j (b a)) (μ.comap b) Ω T where
  measures := L.measures
  probability := L.probability
  test := L.test
  restrict := fun t a => L.restrict t (b a)
  integrable := by
    intro t
    change Integrable ((fun a => (L.restrict t a)^2) ∘ b) _
    rw [← hb.integrable_map_iff,hb.map_comap,
      Measure.restrict_eq_self_of_ae_mem ha]
    exact L.integrable t
  weak := by
    intro t
    rw [← hb.integral_map (fun a => (L.restrict t a)^2),hb.map_comap,
      Measure.restrict_eq_self_of_ae_mem ha]
    exact L.weak t
  mult := L.mult
  product_rule := L.product_rule
  parts := L.parts
  quotient := L.quotient
  preserves := L.preserves
  identifies := L.identifies
  approximation := by
    intro j ε he
    obtain ⟨t,A,hw,ha⟩ := L.approximation j ε he
    exact ⟨t,A,fun a => hw (b a),ha⟩

def restrictTo {s : Set Y} (hs : MeasurableSet s) (ha : ∀ᵐ a ∂μ, a ∈ s) :
    Localization C (fun j a => g j a.val) (μ.comap (Subtype.val : s → Y)) Ω T :=
  L.pull (MeasurableEmbedding.subtype_coe hs) (by simpa only [Subtype.range_coe] using ha)

theorem restrict_law [TopologicalSpace Y] [SecondCountableTopology Y] [IsProbabilityMeasure μ]
    (hE : ∀ i, 0 < (P i).energy 0) {s : Set Y} (hs : MeasurableSet s)
    (hsep : ∀ a ∉ s, ∃ t : T, Continuous (L.restrict t) ∧ L.restrict t a ≠ 0 ∧
       ∀ᶠ i in atTop, L.mult t ((P i).missing 0) ∈ (P i).K) :
    IsProbabilityMeasure (μ.comap (Subtype.val : s → Y)) ∧
      Nonempty (Localization C (fun j a => g j a.val) (μ.comap (Subtype.val : s → Y)) Ω T) := by
  have ha := L.support hE hsep
  refine ⟨(MeasurableEmbedding.subtype_coe hs).isProbabilityMeasure_comap ?_,⟨L.restrictTo hs ha⟩⟩
  simpa only [Subtype.range_coe] using ha

end Polygon.Capacity.Localization
