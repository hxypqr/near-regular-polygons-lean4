import Polygon.CapacitySides

/-! On each parametrized open side the density is the squared normal
derivative times a convex function. Finiteness of the ambient measure
implies integrability, including at the excluded endpoints. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set MeasureTheory Filter
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y] {γ : ℝ → Y}
    {s : Y → ℝ} {q h : ℝ → ℝ}

def density (q h : ℝ → ℝ) (x : ℝ) := ENNReal.ofReal (q (fold x) * h x)

def law (γ : ℝ → Y) (q h : ℝ → ℝ) : Measure Y :=
  ((volume.restrict (Ioo (0:ℝ) 1)).withDensity (density q h)).map γ

lemma fold_interior {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : fold x ∈ Ioc 0 edge := by
  refine ⟨lt_min hx.1 (sub_pos.mpr hx.2),?_⟩
  exact (fold_maps (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)).2

lemma density_meas (hq : Hinge.Weight q) (hh : Full h) :
    AEMeasurable (density q h) (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hc : ContinuousOn (q ∘ fold) (Ioo (0:ℝ) 1) :=
    hq.cont.comp fold_cont.continuousOn (fun _ hx => Ioc_subset_Icc_self (fold_interior hx))
  exact ((hc.mul (hh.convex.continuousOn isOpen_Ioo)).aemeasurable
    measurableSet_Ioo).ennreal_ofReal

lemma density_val (hq : Hinge.Weight q) (hh : Full h) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (density q h x).toReal = q (fold x) * h x :=
  ENNReal.toReal_ofReal (mul_nonneg (hq.pos _ (fold_interior hx).1 (fold_interior hx).2).le
    (hh.nonneg x hx))

lemma law_integrable (hq : Hinge.Weight q) (hh : Full h) (hγ : Measurable γ)
    (hfin : law γ q h univ < ⊤) :
    IntervalIntegrable (fun x => q (fold x) * h x) volume 0 1 := by
  rw [law,Measure.map_apply hγ MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hfin
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,IntegrableOn,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply (integrable_toReal_of_lintegral_ne_top (density_meas hq hh) hfin.ne).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact density_val hq hh hx

lemma law_eval (hq : Hinge.Weight q) (hh : Full h) (hγ : Measurable γ)
    (hs : ∀ x ∈ Ioo (0:ℝ) 1, s (γ x) = fold x) {f : ℝ → ℝ}
    (hf : Measurable (fun y => f (s y))) :
    (∫ y, f (s y) ∂law γ q h) =
      ∫ x in (0:ℝ)..1, q (fold x) * h x * f (fold x) := by
  rw [law,integral_map hγ.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (density_meas hq hh)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [smul_eq_mul,density_val hq hh hx,hs x hx]

end Polygon.Capacity.Side
