import Polygon.CapacityBesselEnergyBound

/-! # Pointwise Bessel estimate with an explicit dependence on radius and amplitude -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set Expansion

def angularCost : ℝ := 3 * (2 + 2*total)

lemma angularCost_large : 1 ≤ angularCost := by
  unfold angularCost
  linarith [total_nonneg]

theorem amplitude {S : Bessel.Chart} {f : Plane → ℝ} {Λ b : ℝ}
    (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1)
    (hb : ∀ t ∈ Icc 0 π, |f (S.point 1 t)| ≤ b)
    {r θ : ℝ} (hr : r ∈ Ioo 0 (S.ρ/2)) (ht : θ ∈ Ioo 0 (π/S.ν)) :
    |f (S.vertex + r • Bessel.ray (S.β + θ))| ≤
      r^S.ν * (angularCost * (b / S.ρ^S.ν)) := by
  let T := h.sector h₀ h₁
  have hc : ∀ j, |T.expansion.coeff j| ≤ 3 * (b / S.ρ^S.ν) := by
    apply T.coefficient_bound
    intro t h'
    rw [show T.trace t = _ from h.trace h₀ h₁ t h',abs_div,
      abs_of_pos (Real.rpow_pos_of_pos S.radius_pos _)]
    exact div_le_div_of_nonneg_right (hb t h') (Real.rpow_nonneg S.radius_pos.le _)
  obtain ⟨hx,hx'⟩ := Expansion.scaled S.radius_pos hr.1 hr.2
  have hC := (abs_nonneg _).trans (hc 1)
  have hM : 0 ≤ remConst (3 * (b / S.ρ^S.ν)) :=
    (constants hC).1
  have hv : |T.expansion.value S.ρ r θ| ≤ angularCost * (b / S.ρ^S.ν) := by
    have hh := (abs_sub_abs_le_abs_sub _ _).trans
      (T.expansion.remainder_bound hc hx hx'.le (T.ν*θ))
    refine (sub_le_iff_le_add'.mp hh).trans
      ((add_le_add (hc 1) (mul_le_of_le_one_right hM (by linarith : r/S.ρ ≤ 1))).trans_eq ?_)
    unfold angularCost remConst
    ring
  rw [← h.solution h₀ h₁ r θ (Ioo_subset_Icc_self ht),
    T.solution_eq S.radius_pos hr ht,Expansion.wave,abs_mul,abs_mul,
    abs_of_pos (rpow_pos_of_pos hr.1 _)]
  exact mul_le_mul (mul_le_of_le_one_right (rpow_nonneg hr.1.le _) (abs_sin_le_one _))
    hv (abs_nonneg _) (rpow_nonneg hr.1.le _)

end Polygon.Sharp.Truncate
