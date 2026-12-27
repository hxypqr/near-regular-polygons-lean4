import Polygon.CapacityBesselPlanarArc

/-! The reconstructed Fourier series bounds the actual energy
density uniformly even as the radius tends to zero. -/

noncomputable section
namespace Polygon.Capacity
open Set Real

lemma Expansion.polar_bound (T : Expansion) {C R : ℝ} (hR : 0 < R)
    (hc : ∀ n, |T.coeff n| ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo 0 (R/2), ∀ θ, ‖T.polar R r θ‖ ≤ D := by
  let M := modulus R C
  have hC := (abs_nonneg _).trans (hc 1)
  have hM : 0 ≤ M := modulus_nonneg hR hC
  have hν := zero_le_one.trans T.low
  refine ⟨R^(T.ν-1) * (T.ν * (C+M*R) + R*M),by positivity,?_⟩
  intro r hr θ
  have hr' := hr.1.le
  have hs : r ≤ R := by linarith [hr.2]
  have hv : |T.value R r θ| ≤ C + M*R := by
    have hh := (abs_sub_abs_le_abs_sub _ _).trans (T.value_estimate hc hR hr.1 hr.2 θ)
    exact (sub_le_iff_le_add'.mp hh).trans
      (add_le_add (hc 1) (mul_le_mul_of_nonneg_left hs hM))
  rw [polar,polarGradient,norm_smul,Real.norm_of_nonneg (rpow_nonneg hr' _)]
  refine mul_le_mul (rpow_le_rpow hr' hs (sub_nonneg.mpr T.low)) ?_
    (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,angular_unit,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left hv hν
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr']
    exact mul_le_mul ((mul_le_of_le_one_right hr' (abs_sin_le_one _)).trans hs)
      (T.gradient_estimate hc hR hr.1 hr.2 θ) (norm_nonneg _) hR.le

namespace Bessel.Chart

variable {S : Chart} {f : Plane → ℝ} {Λ : ℝ}

theorem Classical.energy_bound (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1) :
    ∃ C : ℝ, ∀ r ∈ Ioo 0 (S.ρ/2), ∀ θ ∈ Ioo 0 (π/S.ν), ‖S.energy f r θ‖ ≤ C := by
  let T := h.sector h₀ h₁
  obtain ⟨M,hM⟩ := T.uniform_bound
  obtain ⟨D,_,hd⟩ := T.expansion.polar_bound S.radius_pos hM
  refine ⟨S.ρ * D^2,?_⟩
  intro r hr θ ht
  have hi : r ∈ Ioo 0 S.ρ := ⟨hr.1,by linarith [S.radius_pos,hr.2]⟩
  have he : S.energy f r θ = T.expansion.polarDensity S.ρ r θ :=
    (h.energy h₀ h₁ hi ht).symm.trans (T.energy_eq S.radius_pos hr ht)
  rw [he,Expansion.polarDensity,Real.norm_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
  exact mul_le_mul hi.2.le (pow_le_pow_left₀ (norm_nonneg _) (hd r hr θ) _)
    (sq_nonneg _) S.radius_pos.le

end Bessel.Chart
end Polygon.Capacity
