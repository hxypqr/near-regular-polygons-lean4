import Polygon.CapacityStripIntegrals
import Polygon.CapacityOpenEdge
import Polygon.CapacityEdges

/-! Identification from compact interval measurements of normalized
strip areas, with no prescribed limiting profile. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {F : ℕ → ℝ → ℝ} {φ : ℕ → ℕ} {h q : ℝ → ℝ} {η : Measure ℝ}

/-- Local strip measurements before extracting a convex limit. The area
is taken relative to the energy of the projected ground state. -/
def StripMass (q : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (η : Measure ℝ) : Prop :=
  ∀ a b, 0 < a → a < b → b < 1 →
    Tendsto (fun j => ∫ x in a..b, q (fold x) * F j x) atTop (𝓝 (η.real (Ioc a b)))

lemma Graph.measure (H : Graph F) (hφ : StrictMono φ)
    (ht : TendstoLocallyUniformlyOn (F ∘ φ) h atTop (Ioo 0 1))
    (hh : Full h) (hq : Hinge.Weight q)
    (hη : η (Ioo (0:ℝ) 1) < ⊤) (hm : StripMass q F η) :
    η.restrict (Ioo 0 1) = (volume.restrict (Ioo (0:ℝ) 1)).withDensity (density q h) := by
  rw [← restrict_withDensity measurableSet_Ioo]
  apply open_ext _ _ hη
  intro a b ha hab hb
  have hinc : Icc a b ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo ha hb
  have hw : ContinuousOn (fun x => q (fold x)) (Ioo 0 1) :=
    hq.cont.comp fold_cont.continuousOn (fun _ hx => Ioc_subset_Icc_self (fold_interior hx))
  have he : η.real (Ioc a b) = (∫ x in a..b, q (fold x) * h x) :=
    tendsto_nhds_unique ((hm a b ha hab hb).comp hφ.tendsto_atTop) (H.integrals hφ ht hw ha hab hb)
  have hi : IntegrableOn (fun x => q (fold x) * h x) (Ioc a b) :=
    ((hw.mul (hh.convex.continuousOn isOpen_Ioo)).mono hinc).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x => q (fold x) * h x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := hinc (Ioc_subset_Icc_self hx)
    exact mul_nonneg (hq.pos _ (fold_interior hx').1 (fold_interior hx').2).le (hh.nonneg _ hx')
  rw [withDensity_apply _ measurableSet_Ioc]
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← intervalIntegral.integral_of_le hab.le,
    ← he,Measure.real,ENNReal.ofReal_toReal (lt_of_le_of_lt
      (measure_mono (Ioc_subset_Icc_self.trans hinc)) hη).ne]

end Polygon.Capacity.Side
