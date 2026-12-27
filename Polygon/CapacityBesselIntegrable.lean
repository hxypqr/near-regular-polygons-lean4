import Polygon.CapacityBesselEnergyBound

/-! Automatic angular and radial integrability of the planar energy. -/

noncomputable section
namespace Polygon.Capacity.Bessel.Chart
open Real MeasureTheory Set Strict

theorem measurable_energy (S : Chart) (f : Plane → ℝ) :
    Measurable (Function.uncurry (S.energy f)) := by
  have hp : Continuous (fun p : ℝ × ℝ => S.vertex + p.1 • ray (S.β + p.2)) := by
    unfold ray
    fun_prop
  exact measurable_fst.mul (((measurable_fderiv ℝ f).comp hp.measurable).norm.pow_const (2:ℕ))

theorem Classical.integrable {S : Chart} {f : Plane → ℝ} {Λ b : ℝ}
    (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1) (hb : 0 < b) (hb' : b ≤ S.ρ/2) :
    (∀ r ∈ Ioo 0 b, IntervalIntegrable (S.energy f r) volume 0 (π/S.ν)) ∧
      IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/S.ν), S.energy f r θ) volume 0 b := by
  obtain ⟨C,hC⟩ := h.energy_bound h₀ h₁
  have hp := (div_pos pi_pos (zero_lt_one.trans_le S.low)).le
  have hm := S.measurable_energy f
  have hbd (r : ℝ) (hr : r ∈ Ioo 0 b) :
      ∀ θ ∈ Ioo 0 (π/S.ν), ‖S.energy f r θ‖ ≤ C :=
    hC r ⟨hr.1,hr.2.trans_le hb'⟩
  constructor
  · intro r hr
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hp]
    have hc : IntegrableOn (fun _ => C) (Ioo 0 (π/S.ν)) :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply Integrable.mono' hc
      ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hbd r hr θ hθ
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    simp only [intervalIntegral.integral_of_le hp,integral_Ioc_eq_integral_Ioo]
    have hc : IntegrableOn (fun _ => C * volume.real (Ioo 0 (π/S.ν))) (Ioo 0 b) :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply Integrable.mono' hc (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo 0 (π/S.ν)))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top (hbd r hr)

end Polygon.Capacity.Bessel.Chart
