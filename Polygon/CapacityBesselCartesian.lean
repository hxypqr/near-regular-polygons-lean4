import Polygon.CapacityBesselClassical

/-! Identification of the sector energy density with the Cartesian
gradient norm squared, including the polar area factor. -/

noncomputable section
namespace Polygon.Capacity.Bessel
open Real Strict Set Filter Topology

lemma norm_ray (f : Plane → ℝ) (p : Plane) (θ : ℝ) :
    ‖(!₂[fderiv ℝ f p (ray θ), fderiv ℝ f p (tangent θ)] : Plane)‖^2 =
    ‖fderiv ℝ f p‖^2 := by
  rw [← grad_norm]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, grad_component, D]
  change (fderiv ℝ f p (ray θ))^2 + (fderiv ℝ f p (tangent θ))^2 = _
  simp only [ray,tangent,map_add,map_smul,smul_eq_mul]
  linear_combination ((fderiv ℝ f p (axis 0))^2 + (fderiv ℝ f p (axis 1))^2)
    * cos_sq_add_sin_sq θ

namespace Chart
variable {S : Chart} {f : Plane → ℝ} {Λ r θ : ℝ}

lemma Classical.inner_smooth (h : S.Classical f Λ)
    (hr : r ∈ Ioo 0 S.ρ) (ht : θ ∈ Ioo 0 (π/S.ν)) :
    ContDiffAt ℝ 2 f (S.vertex + r • ray (S.β + θ)) := by
  have hp := zero_lt_one.trans_le S.low
  have h₁ : r / S.ρ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr.1 S.radius_pos,(div_lt_one S.radius_pos).mpr hr.2⟩
  have h₂ : S.ν * θ ∈ Icc 0 π :=
    ⟨(mul_pos hp ht.1).le,by rw [mul_comm]; exact ((lt_div_iff₀ hp).mp ht.2).le⟩
  have hh := h.regular _ h₁ _ h₂
  rw [point,angle,mul_div_cancel₀ _ S.radius_pos.ne',mul_div_cancel_left₀ _ hp.ne'] at hh
  exact hh

theorem Classical.energy (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1)
    (hr : r ∈ Ioo 0 S.ρ) (ht : θ ∈ Ioo 0 (π/S.ν)) :
    (h.sector h₀ h₁).energyDensity S.ρ r θ =
      r * ‖fderiv ℝ f (S.vertex + r • ray (S.β + θ))‖^2 := by
  let p := S.vertex + r • ray (S.β + θ)
  have hf := ((h.inner_smooth hr ht).differentiableAt (by norm_num)).hasFDerivAt
  have ha : HasDerivAt (fun s => (h.sector h₀ h₁).solution S.ρ s θ)
      (fderiv ℝ f p (ray (S.β + θ))) r := by
    apply (hf.comp_hasDerivAt (f := fun s => S.vertex + s • ray (S.β + θ)) r
      (by simpa using! ((hasDerivAt_id' r).smul_const (ray (S.β + θ))).const_add S.vertex)).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => h.solution h₀ h₁ s θ (Ioo_subset_Icc_self ht)
  have hb : HasDerivAt ((h.sector h₀ h₁).solution S.ρ r)
      (fderiv ℝ f p (r • tangent (S.β + θ))) θ := by
    have hd : HasDerivAt (fun a => S.vertex + r • ray (S.β + a))
        (r • tangent (S.β + θ)) θ := by
      simpa using! (((ray_deriv (S.β + θ)).scomp θ
        ((hasDerivAt_id' θ).const_add S.β)).const_smul r).const_add S.vertex
    apply (hf.comp_hasDerivAt (f := fun a => S.vertex + r • ray (S.β + a)) θ hd).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with a hat
    exact h.solution h₀ h₁ r a (Ioo_subset_Icc_self hat)
  rw [BesselSector.energyDensity,ha.deriv,hb.deriv,map_smul,smul_eq_mul,
    mul_div_cancel_left₀ _ hr.1.ne',norm_ray]

end Chart
end Polygon.Capacity.Bessel
