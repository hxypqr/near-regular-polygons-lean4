import Polygon.OrbitSectorTrace
import Polygon.OrbitSectorSemigroup
import Polygon.OrbitSectorDiagonal

/-! # Angular trace of the actual infinite sector

The diagonal is recovered from the sine moments of its two angle
variables. Only equal-radius data are needed in this reduction.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

def eval (δ u a : ℝ) := point ((π-δ)*a) u

def circle (δ u v a b : ℝ) := kernel δ (1/2) (eval δ u a) (eval δ v b)

lemma eval_cont (δ u : ℝ) : Continuous (eval δ u) :=
  point_continuous.comp (show Continuous (fun a : ℝ => ((π-δ)*a,u)) by fun_prop)

variable {δ u : ℝ}

lemma row_meas (hd : δ ∈ Ioo 0 π) (u t : ℝ) :
    Measurable (Function.uncurry (fun a => kernel δ t (eval δ u a))) := by
  have hc : Measurable (fun p : ℝ × Plane => (eval δ u p.1,p.2)) :=
    ((eval_cont δ u).measurable.comp measurable_fst).prodMk measurable_snd
  change Measurable (fun p : ℝ × Plane => kernel δ t (eval δ u p.1) p.2)
  simpa only [Function.comp_def,Function.uncurry] using (measurable hd t).comp hc

set_option maxHeartbeats 800000 in
lemma row_int (hd : δ ∈ Ioo 0 π) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (Function.uncurry (fun a => kernel δ t (eval δ u a))) (unit.prod volume) := by
  apply (integrable_prod_iff (row_meas hd u t).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun a => integrable hd ht (eval δ u a),?_⟩
  apply (integrable_const (μ:=unit) (1:ℝ)).mono'
    ((row_meas hd u t).stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
  filter_upwards with a
  have hb (x : Plane) : (∫ y, ‖kernel δ t x y‖) ≤ 1 := by
    rw [← Kernel.gauss_mass ht x]
    refine integral_mono (integrable hd ht x).norm (Kernel.gauss_int ht x) ?_
    intro y
    change ‖kernel δ t x y‖ ≤ Kernel.gauss t x y
    rw [Real.norm_of_nonneg (pos δ ht _ _)]
    exact upper δ ht x y
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hb (eval δ u a)

def family (hd : δ ∈ Ioo 0 π) (u : ℝ) : Rows where
  F a := kernel δ (1/4) (eval δ u a)
  C := 1/(4*π*(1/4))
  nonneg := by positivity
  meas := row_meas hd u _
  bound := fun a z => by
    rw [Real.norm_of_nonneg (pos δ (by norm_num : (0:ℝ) < 1/4) _ _)]
    exact uniform δ (by norm_num) _ _
  int := row_int hd u (by norm_num)

theorem trace (hd : δ ∈ Ioo 0 π) (u : ℝ) :
    HasSum (Rows.moment (circle δ u u)) (∫ a, circle δ u u a a ∂unit) := by
  apply (family hd u).trace
  intro a b
  have h := semigroup hd (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/4)
    (eval δ u a) (eval δ u b)
  rw [show (1:ℝ)/4 + 1/4 = 1/2 by norm_num] at h
  exact h

lemma angular_eq (hd : δ ∈ Ioo 0 π) (hu : 0 < u) :
    Angle.angular δ u = (π-δ)*(2*π) * (∫ a, circle δ u u a a ∂unit) := by
  have hp := sub_pos.mpr hd.2
  let f := fun a => Angle.survivor δ 0 (Angle.distances δ (a,u))
  have he : Angle.angular δ u = (π-δ) * ∫ a, f ((π-δ)*a) ∂unit := by
    unfold Angle.angular unit
    rw [← integral_Icc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hp.le,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left f hp.ne',mul_one,mul_zero,smul_eq_mul,
      mul_inv_cancel_left₀ hp.ne']
  rw [he,mul_assoc]
  apply congrArg ((π-δ)*·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  exact diagonal hd ⟨mul_pos hp ha.1,mul_lt_of_lt_one_right hp ha.2⟩ hu

def RadialMoments : Prop := ∀ δ ∈ Ioo 0 π, ∀ᵐ u ∂Angle.ray, ∀ n,
  Rows.moment (circle δ u u) n =
    exp (-u)/(π-δ) * Angle.bessel (Angle.order (Angles.ratio δ) n) u

theorem RadialMoments.expansion (h : RadialMoments) : Angle.AngularExpansion := by
  intro δ hd
  filter_upwards [h δ hd,ae_restrict_mem measurableSet_Ioi] with u he hu
  have hp := sub_pos.mpr hd.2
  rw [angular_eq hd hu,← (trace hd u).tsum_eq]
  simp_rw [he]
  rw [tsum_mul_left]
  field_simp

theorem RadialMoments.classical (h : RadialMoments) : ClassicalPolygon := h.expansion.classical

end CornerRate.Sector
end Polygon
