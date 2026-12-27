import Polygon.OrbitWordParamConeRadialWeight
import Polygon.OrbitWordParamConeMajorant

/-! # Uniform quadratic separation on the hyperbolic diffraction sheet -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}


private lemma sep_cosh {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) :
    (u-v)^2 ≤ 8*|cosh u - cosh v| := by
  have hs := mul_nonneg (sinh_nonneg_iff.mpr (sub_nonneg.mpr h)) (sinh_nonneg_iff.mpr hv)
  have hc := mul_nonneg (sub_nonneg.mpr (one_le_cosh (u-v))) (sub_nonneg.mpr (one_le_cosh v))
  have he : cosh (u-v)*cosh v + sinh (u-v)*sinh v = cosh u := by
    rw [← cosh_add,sub_add_cancel]
  linarith [cosh_lower (sub_nonneg.mpr h), le_abs_self (cosh u - cosh v)]

lemma length_gap {u v : ℝ} (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a^2*(u-v)^2 ≤ 4 * |length r s u ^ 2 - length r s v ^ 2| := by
  have hr' := ha.trans_le hr
  have hs' := ha.trans_le hs
  have hh : (u-v)^2 ≤ 8*|cosh u - cosh v| := by
    rcases le_total u v with h | h
    · rw [← neg_sub v u,neg_sq,abs_sub_comm]
      exact sep_cosh hu h
    · exact sep_cosh hv h
  rw [length_sq hr' hs',length_sq hr' hs',add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < 2*r*s)]
  calc
    _ ≤ r*s*(8*|cosh u-cosh v|) := mul_le_mul (by rw [sq]; gcongr) hh
      (sq_nonneg _) (by positivity)
    _ = _ := by ring

private lemma reaches {B : ℝ} (hr : 0 < r) (hs : 0 < s) (hB : r+s ≤ B) :
    ∃ v : ℝ, 0 ≤ v ∧ length r s v = B := by
  have hb : 0 < B := (add_pos hr hs).trans_le hB
  let z := (B^2-r^2-s^2)/(2*r*s)
  have hz : 1 ≤ z := (le_div_iff₀ (by positivity : 0 < 2*r*s)).mpr (by
    nlinarith [pow_le_pow_left₀ (by positivity) hB 2])
  refine ⟨|arcosh z|,abs_nonneg _,?_⟩
  have he : length r s |arcosh z| ^ 2 = B^2 := by
    rw [length_sq hr hs,cosh_abs,cosh_arcosh hz,
      show 2*r*s*z = B^2-r^2-s^2 from mul_div_cancel₀ _ (by positivity)]
    ring
  nlinarith [length_ge hr hs |arcosh z|]

/-- The centre is the nonnegative rapidity at the requested time, clipped to
the interval of arrival times seen by the slab. -/
theorem center (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s) (L T : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ u : ℝ, 0 ≤ u → length r s u ≤ L →
      a^2*(u-v)^2 ≤ 8*L*|length r s u - T| := by
  have hr' := ha.trans_le hr
  have hs' := ha.trans_le hs
  obtain ⟨v,hv,hv'⟩ := reaches hr' hs' (le_max_left (r+s) (min T L))
  refine ⟨v,hv,fun u hu hL => ?_⟩
  have hu' := length_ge hr' hs' u
  have hvL : length r s v ≤ L := hv' ▸ max_le (hu'.trans hL) (min_le_right _ _)
  have hT : |length r s u - length r s v| ≤ |length r s u - T| := by
    rw [hv']
    rcases le_total T L with ht | ht
    · rw [min_eq_left ht]
      rcases le_total (r+s) T with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr hu'),
          abs_of_nonneg (sub_nonneg.mpr (h.trans hu'))]
        linarith
    · rw [min_eq_right ht,max_eq_right (hu'.trans hL),abs_of_nonpos (sub_nonpos.mpr hL),
        abs_of_nonpos (sub_nonpos.mpr (hL.trans ht))]
      linarith
  refine (length_gap ha hr hs hu hv).trans ?_
  rw [sq_sub_sq,abs_mul,abs_of_pos (show 0 < length r s u + length r s v by
    linarith [length_ge hr' hs' v])]
  calc
    _ ≤ 4 * ((2*L) * |length r s u - T|) := by
        gcongr <;> linarith
    _ = _ := by ring

end Polygon.CornerRate.Sector.Radial
