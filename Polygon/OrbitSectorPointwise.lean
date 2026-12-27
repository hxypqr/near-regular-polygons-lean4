import Polygon.OrbitSectorInversion
import Polygon.OrbitSectorTheorem
import Polygon.OrbitAngleDiagonal

/-! # Pointwise diagonal expansion of the infinite sector heat kernel -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

variable {δ u a : ℝ}

def coeff (δ u : ℝ) (n : ℕ) :=
  exp (-u)/(π-δ) * Angle.bessel (Angle.order (Angles.ratio δ) n) u

lemma component_value (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (ha : a ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    component δ n u a u = coeff δ u n * basisFun n a := by
  rw [propagation.modes.off_diagonal hd hu n ha hu,profile,sq_sqrt hu.le,
    mul_self_sqrt hu.le,show -(u+u)/2 = -u by ring,coeff]
  ring

lemma coeff_sum (hd : δ ∈ Ioo 0 π) (hu : 0 < u) : Summable (coeff δ u) := by
  apply (trace hd u).summable.congr
  intro n
  conv_rhs => rw [← mul_one (coeff δ u n),← basis_sq n]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  change basisFun n b * component δ n u b u = _
  rw [component_value hd hu hb]
  ring

lemma pointwise (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n => coeff δ u n * basisFun n a * basisFun n a) (circle δ u u a a) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hp := sub_pos.mpr hd.2
  have hx : eval δ u a ∈ cone δ :=
    point_mem hd ⟨mul_pos hp ha.1,mul_lt_of_lt_one_right hp ha.2⟩ hu
  have hc : ContinuousAt (circle δ u u a) a := by
    have he : circle δ u u a = fun b => kernel δ (1/2) (eval δ u b) (eval δ u a) :=
      funext fun b => symm hd _ _ _
    rw [he]
    exact (continuous_left hd ht hx _).comp (eval_cont δ u).continuousAt
  have hi : Integrable (circle δ u u a) unit := by
    apply (integrable_const (μ:=unit) (1/(4*π*(1/2)))).mono'
      ((row hd (1/2) (eval δ u a)).comp (eval_cont δ u).measurable).aestronglyMeasurable
    filter_upwards with b
    change ‖kernel δ (1/2) _ _‖ ≤ _
    rw [Real.norm_of_nonneg (pos δ ht _ _)]
    exact uniform δ ht _ _
  have hs : Summable (fun n => coeff δ u n * basisFun n a) := by
    apply Summable.of_norm_bounded ((coeff_sum hd hu).norm.mul_right (sqrt 2))
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (basis_bound n a) (norm_nonneg _)
  exact invert hi hc ha hs (component_value hd hu ha)

theorem diagonal_series (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (ha : a ∈ Ioo 0 (π-δ)) :
    HasSum (fun n => Angle.mode δ u n a) (Angle.survivor δ 0 (Angle.distances δ (a,u))) := by
  have hp := sub_pos.mpr hd.2
  let b := a/(π-δ)
  have hb : b ∈ Ioo (0:ℝ) 1 := ⟨div_pos ha.1 hp,(div_lt_one hp).mpr ha.2⟩
  have he : (π-δ)*b = a := by unfold b; field_simp
  have hh := (pointwise hd hu hb).mul_left (2*π)
  have hc : circle δ u u b b = kernel δ (1/2) (point a u) (point a u) := by
    rw [circle,eval,he]
  rw [hc,← diagonal hd ha hu] at hh
  apply hh.congr_fun
  intro n
  have hv := wave_eval hd n hb hu
  rw [azimuth_eval hd hb hu,he] at hv
  rw [← hv,coeff,Angle.mode]
  linear_combination -(2 * π / (π-δ) * exp (-u) *
    Angle.bessel (Angle.order (Angles.ratio δ) n) u *
    sin (Angle.order (Angles.ratio δ) n * a)^2) * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem sector_diagonal : Angle.SectorDiagonal := by
  intro δ hd
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha using diagonal_series hd hu ha

end CornerRate.Sector
end Polygon
