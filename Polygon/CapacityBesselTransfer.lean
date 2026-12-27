import Polygon.CapacityBesselArea

/-! Transfer a polar energy integral to a subregion of the plane.
If the inner body misses the sector, the energy is bounded by the
norm of any L² field agreeing with the outer gradient off that body. -/

noncomputable section
namespace Polygon.Capacity.Bessel.Chart
open Real MeasureTheory Set Filter Metric Strict

variable {S : Chart} {f : Plane → ℝ} {Λ b : ℝ}

lemma cut_mono (S : Chart) {a b : ℝ} (h : a ≤ b) : S.cut a ⊆ S.cut b :=
  image_mono (image_mono (prod_mono (Ioo_subset_Ioo_right h) (Subset.refl _)))

theorem Classical.integral (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1)
    (hb : 0 < b) (hb' : b ≤ S.ρ/2) :
    (∫ r in (0:ℝ)..b, ∫ θ in (0:ℝ)..(π/S.ν), S.energy f r θ) =
    ∫ p in S.cut b, ‖fderiv ℝ f p‖^2 := by
  obtain ⟨C,hC⟩ := h.energy_bound h₀ h₁
  have hp := (div_pos pi_pos (zero_lt_one.trans_le S.low)).le
  have hm : MeasurableSet (S.rect b) := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : (volume.prod volume) (S.rect b) ≠ ⊤ := by
    rw [rect, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have hi : Integrable (Function.uncurry (S.energy f))
      ((volume.restrict (Ioo 0 b)).prod (volume.restrict (Ioo 0 (π/S.ν)))) := by
    rw [Measure.prod_restrict]
    apply Integrable.mono' (integrableOn_const (C := C) hs)
      (S.measurable_energy f).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with p hp
    exact hC p.1 ⟨hp.1.1,hp.1.2.trans_le hb'⟩ _ hp.2
  rw [S.area_formula, rect, ← Measure.prod_restrict]
  simp only [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hp,
    integral_Ioc_eq_integral_Ioo]
  exact (integral_prod _ hi).symm

theorem Classical.transfer (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1)
    {v : Strict.Vector} {K : Body}
    (hv : ∀ᵐ p ∂volume, p ∈ S.cut S.ρ → p ∉ K.pts → ‖fderiv ℝ f p‖ = ‖v p‖)
    (hb : 0 < b) (hb' : b ≤ S.ρ/2) (hd : Disjoint (ball S.vertex b) K.pts) :
    (∫ r in (0:ℝ)..b, ∫ θ in (0:ℝ)..(π/S.ν), S.energy f r θ) ≤ ‖v‖^2 := by
  have hρ : b ≤ S.ρ := by linarith [S.radius_pos]
  rw [h.integral h₀ h₁ hb hb',← real_inner_self_eq_norm_sq,L2.inner_def]
  have he : (∫ p in S.cut b, ‖fderiv ℝ f p‖^2) =
      ∫ p in S.cut b, inner ℝ (v p) (v p) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem (S.cut_measurable b)] with p hp hm
    have hn : p ∉ K.pts := fun ha => disjoint_left.mp hd (S.cut_subset hρ hm).2 ha
    rw [hp (S.cut_mono hρ hm) hn,real_inner_self_eq_norm_sq]
  rw [he]
  apply setIntegral_le_integral (L2.integrable_inner v v)
  exact Eventually.of_forall fun _ => real_inner_self_nonneg

end Polygon.Capacity.Bessel.Chart
