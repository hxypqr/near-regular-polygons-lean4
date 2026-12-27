import Polygon.CapacityRemoved
import Polygon.CapacityThin

/-! The Euclidean coordinate area of a literal cut equals the integral of
the lower section. On each compact subinterval it is controlled by
the energy of the gradient correction. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter
open scoped ENNReal

variable {a b : ℝ} {K : ℕ → Set (ℝ × ℝ)}

lemma volume_region {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    (volume.prod volume) (region f a b) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hf.intervalIntegrable_of_Icc (μ := volume) hab)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hn x (Ioc_subset_Icc_self hx)
  rw [Measure.prod_apply (region_meas hf),intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal hi hnn,← lintegral_indicator measurableSet_Ioc]
  exact lintegral_congr fun x => by
    by_cases hx : x ∈ Ioc a b
    · have h : Prod.mk x ⁻¹' region f a b = Ioc 0 (f x) := by
        ext y
        exact ⟨fun t => t.2,fun t => ⟨hx,t⟩⟩
      rw [indicator_of_mem hx,h,Real.volume_Ioc,sub_zero]
    have h : Prod.mk x ⁻¹' region f a b = ∅ := by
      ext y
      exact ⟨fun t => (hx t.1).elim,fun t => t.elim⟩
    rw [h,measure_empty,indicator_of_notMem hx]

theorem Sections.volume_removed (h : Sections K) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ i in atTop,
      (volume.prod volume) (removed (K i) a b d) =
        ENNReal.ofReal (∫ x in a..b, height (K i) x) := by
  obtain ⟨r,hr,he⟩ := h.removed_ae ha hab hb
  refine ⟨r,hr,fun d hd => ?_⟩
  filter_upwards [he d hd,h.contact.compact ha hab hb] with i hi hf
  rw [← measure_congr hi, volume_region hab.le hf.1 hf.2]

theorem Sections.volume_bound {E : ℕ → ℝ} {G : ℕ → ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (h : Sections K) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (he : ∀ i, 0 < E i) (hq : Hinge.Weight q) (hG : Field G (fun x => q (fold x)) a b)
    (ht : ∀ᶠ i in atTop, stripEnergy (G i) (height (K i)) a b ≤ E i) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ i in atTop,
      (volume.prod volume) (removed (K i) a b d) ≤ ENNReal.ofReal (C * E i) := by
  obtain ⟨r,hr,hv⟩ := h.volume_removed ha hab hb
  obtain ⟨C,hC⟩ := area_bound h.contact he ha hab hb hq hG (h.thin ha hab hb)
    (m := 1) (ht.mono fun i hi => (div_le_one (he i)).mpr hi)
  refine ⟨r,max C 1,hr,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun d hd => ?_⟩
  filter_upwards [hv d hd,hC] with i hi hc
  rw [hi]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (he i)).mp
  rw [← intervalIntegral.integral_div]
  exact hc.trans (le_max_left ..)

end Polygon.Capacity.Side
