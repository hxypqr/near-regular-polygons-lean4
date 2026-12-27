import Polygon.SharpTruncateSector
import Polygon.SharpTruncateGrowth
import Polygon.SharpTruncateUniformModes

/-! # A uniform corner estimate over the full spectrum

Choose a chart radius a/(1+λ). Within a quarter radius use the Bessel
bound. Outside it the global heat-kernel bound suffices. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open Set Corner
open scoped RealInnerProductSpace

lemma uniform_radius {a L : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hl : 0 < L) :
    0 < a / (1+L) ∧ a / (1+L) ≤ a ∧ L*(a / (1+L))^2 ≤ 1 := by
  refine ⟨by positivity,div_le_self ha.le (by linarith),?_⟩
  rw [div_pow,← mul_div_assoc,div_le_one (by positivity)]
  have h : a^2 ≤ 1 := pow_le_one₀ ha.le ha'
  nlinarith [mul_le_of_le_one_right hl.le h]

lemma uniform_power {a t ν : ℝ} (ha : 0 < a) (ht : 0 < t) (hu : ν ≤ 4) :
    ∃ B : ℝ, 0 < B ∧ ∀ L h : ℝ, 0 < L → 0 < h →
      (4*h)^ν * (angularCost * (cost (t/2) * exp (t/2*L) / (a/(1+L))^ν)) ≤
        (B * exp (t*L)) * h^ν := by
  obtain ⟨C,hC,hb⟩ := exp_dom 4 (half_pos ht)
  have hA := zero_lt_one.trans_le angularCost_large
  have hc := cost_pos (half_pos ht)
  refine ⟨(4:ℝ)^ν * angularCost * cost (t/2) / a^ν * C,by positivity,?_⟩
  intro L h hl hh
  have he : (1+L)^ν ≤ C * exp (t/2*L) := by
    refine (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+L) hu).trans ?_
    norm_cast
    exact hb L hl.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hh.le,Real.div_rpow ha.le (by positivity),
    div_div_eq_mul_div]
  have he' : (4:ℝ)^ν * h^ν * (angularCost *
      (cost (t/2) * exp (t/2*L) * (1+L)^ν / a^ν)) ≤
      4^ν * h^ν * (angularCost * (cost (t/2) * exp (t/2*L) * (C*exp (t/2*L)) / a^ν)) := by
    gcongr
  refine he'.trans_eq ?_
  rw [show t*L = t/2*L + t/2*L by ring,exp_add]
  ring

end Polygon.Sharp.Truncate

