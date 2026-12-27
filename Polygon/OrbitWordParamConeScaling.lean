import Polygon.OrbitWordParamConeBessel

/-! # Scaling the Bessel expansion to all positive times -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Kernel Tangential Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma cone_scale (δ : ℝ) {r : ℝ} (hr : 0 < r) (x : Plane) :
    r • x ∈ cone δ ↔ x ∈ cone δ := by
  change (face 0 (r • x) < 0 ∧ face δ (r • x) < 0) ↔ face 0 x < 0 ∧ face δ x < 0
  have h (z : ℝ) : r * z < 0 ↔ z < 0 := by
    simpa only [mul_zero] using (show r * z < r * 0 ↔ z < 0 from mul_lt_mul_iff_of_pos_left hr)
  simp only [map_smul,smul_eq_mul,h]

lemma stays_scale (δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    stays δ (1/2) ((sqrt (2*t))⁻¹ • x) ((sqrt (2*t))⁻¹ • y) = stays δ t x y := by
  have h : 0 < sqrt (2*t) := by positivity
  ext p
  apply forall_congr'
  intro i
  have hw : walk (1/2) ((sqrt (2*t))⁻¹ • x) ((sqrt (2*t))⁻¹ • y) p i =
      (sqrt (2*t))⁻¹ • walk t x y p i := by
    rw [walk,walk,show 2*((1:ℝ)/2) = 1 by norm_num,sqrt_one,one_smul,
      smul_add,smul_add,inv_smul_smul₀ h.ne']
    module
  rw [hw,cone_scale δ (inv_pos.mpr h)]

def besselSeries (δ t : ℝ) (x y : Plane) :=
  (2*t)⁻¹ * besselHalf δ ((sqrt (2*t))⁻¹ • x) ((sqrt (2*t))⁻¹ • y)

theorem besselSeries_eq (hd : δ ∈ Ioo 0 π) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    besselSeries δ t x y = kernel δ t x y := by
  have h : 0 < sqrt (2*t) := by positivity
  rw [besselSeries,besselHalf_eq hd,kernel,kernel,stays_scale δ ht,gauss,gauss,
    dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr h).le,mul_pow,inv_pow,
    sq_sqrt (by positivity : 0 ≤ 2*t),show -((2*t)⁻¹*dist x y^2)/(4*(1/2)) =
      -(dist x y)^2/(4*t) by field_simp]
  field_simp

end Polygon.CornerRate.Sector
