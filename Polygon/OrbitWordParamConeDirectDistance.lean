import Polygon.OrbitWordParamConeOffSheets

/-! # The physical distance is shortest among all reflected and diffracted paths -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector Construction
namespace Slab
variable {δ : ℝ} {x y : Plane}

lemma polar_distance (hd : δ ∈ Ioo 0 π) (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ) :
    dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2*‖x‖*‖y‖*cos (azimuth x - azimuth y) := by
  have h : inner ℝ x y = ‖x‖*‖y‖*cos (azimuth x - azimuth y) := by
    have he := congrArg₂ (inner ℝ) (azimuth_data hd hx).2.2 (azimuth_data hd hy).2.2
    rw [←he,Sector.point,Sector.point,xy_inner,xy_zero,xy_one,sqrt_sq (norm_nonneg _),
      sqrt_sq (norm_nonneg _),cos_sub]
    ring
  rw [dist_eq_norm,norm_sub_sq_real,h]
  ring

lemma folded_length (ha : a ∈ Ioo (0:ℝ) w) (hb : b ∈ Ioo (0:ℝ) w) (j : ℤ) (e : Bool) :
    |a-b| ≤ |signedAngle a b e+2*j*w| := by
  have hw := ha.1.trans ha.2
  have hlo := ha.1
  have hhi := ha.2
  have hlo' := hb.1
  have hhi' := hb.2
  rcases le_or_gt 0 j with hj|hj
  · have h₁ := mul_nonneg (show 0 ≤ (j:ℝ) by exact_mod_cast hj) hw.le
    cases e
    · simp only [signedAngle,Bool.false_eq_true,if_false]
      by_cases hz : j = 0
      · simp [hz]
      have h₂ := mul_le_mul_of_nonneg_right
        (show 1 ≤ (j:ℝ) by exact_mod_cast (show 1 ≤ j by omega)) hw.le
      refine le_trans ?_ (le_abs_self _)
      rw [abs_le]
      constructor <;> linarith
    · simp only [signedAngle,if_true]
      refine le_trans ?_ (le_abs_self _)
      rw [abs_le]
      constructor <;> linarith
  have h₂ := mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ -1 by exact_mod_cast (show j ≤ -1 by omega)) hw.le
  refine le_trans ?_ (neg_le_abs _)
  rw [abs_le]
  cases e <;> simp only [signedAngle,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith

lemma direct_distance (hd : δ ∈ Ioo 0 π) (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ)
    (j : ℤ) (e : Bool) (hj : visible (physicalRays δ x y e) j) :
    dist x y ≤ distanceAt (physicalRays δ x y e) j := by
  have hr := (azimuth_data hd hx).1
  have hs := (azimuth_data hd hy).1
  have hle := folded_length (azimuth_data hd hx).2.1 (azimuth_data hd hy).2.1 j e
  have hcos := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hj.le hle
  rw [cos_abs,cos_abs] at hcos
  have hp : 0 ≤ distanceAt (physicalRays δ x y e) j := sqrt_nonneg _
  apply (sq_le_sq₀ dist_nonneg hp).mp
  rw [polar_distance hd hx hy,distanceAt]
  change _ ≤ imageDistance ‖x‖ ‖y‖ (angleAt (physicalRays δ x y e) j) ^ 2
  rw [imageDistance_sq hr hs]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hcos (by positivity)) _

end Slab


end Polygon.Transfer.NormalForm.Cone
