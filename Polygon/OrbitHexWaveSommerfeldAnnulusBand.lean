import Polygon.OrbitHexWaveSommerfeldAnnulus

/-! A Cauchy ridge in the radius is bounded by a shifted Cauchy ridge in
the squared radius. The resulting integral is uniform in the shift. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate CornerRate.Sector
open CornerRate.Angle.Sommerfeld
variable {δ R a b h d C : ℝ}

def band (R h d v : ℝ) :=
  1 + (2*R)*Angle.Sommerfeld.cauchy ((2*R)*h) (v-(min R (max 0 d))^2)

lemma band_cont : Continuous (band R h d) := by
  unfold band Angle.Sommerfeld.cauchy
  fun_prop (disch:=intro x;positivity)

lemma band_pos (hR : 0 < R) (hh : 0 < h) (v : ℝ) : 0 ≤ band R h d v := by
  unfold band Angle.Sommerfeld.cauchy
  positivity

lemma band_bound (hR : 0 < R) (hh : 0 < h) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) :
    1 + Angle.Sommerfeld.cauchy h (r-d) ≤ band R h d (r^2) := by
  let D := min R (max 0 d)
  have hd : 0 ≤ D := le_min hR.le (le_max_left ..)
  have hd' : D ≤ R := min_le_left ..
  have he : |r-D| ≤ |r-d| := by
    rcases le_total d 0 with h | h
    · rw [show D = 0 by simp [D,max_eq_left h,min_eq_right hR.le],
        sub_zero,abs_of_nonneg hr]
      exact (show r ≤ r-d by linarith).trans (le_abs_self _)
    rcases le_total d R with hk | hk
    · simp [D,max_eq_right h,min_eq_right hk]
    rw [show D = R by simp [D,max_eq_right h,min_eq_left hk],
      abs_of_nonpos (sub_nonpos.mpr hr'),abs_of_nonpos (sub_nonpos.mpr (hr'.trans hk))]
    linarith
  have hs : |((2*R)*h)⁻¹ * (r^2-D^2)| ≤ |h⁻¹ * (r-d)| := by
    rw [sq_sub_sq,abs_mul,abs_mul,abs_mul,abs_of_nonneg (add_nonneg hr hd),
      abs_of_pos (by positivity : 0 < ((2*R)*h)⁻¹),abs_of_pos (inv_pos.mpr hh)]
    have hp := mul_le_mul (show r+D ≤ 2*R by linarith) he (abs_nonneg _) (by positivity)
    field_simp
    exact hp
  have ht : (1+(((2*R)*h)⁻¹ * (r^2-D^2))^2) ≤ (1+(h⁻¹ * (r-d))^2) :=
    add_le_add_right (sq_le_sq.mpr hs) _
  unfold band Angle.Sommerfeld.cauchy
  rw [←mul_assoc (2*R),show 2*R*(4/(2*R*h)) = 4/h by field_simp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ht) (by positivity)) _

def mass (R : ℝ) := R^2 + (2*R)*(4*π)

lemma mass_pos (hR : 0 < R) : 0 < mass R := by unfold mass;positivity

lemma band_integral (hR : 0 < R) (hh : 0 < h) :
    (∫ v in Ioc (0:ℝ) (R^2), band R h d v) ≤ mass R := by
  have hp : 0 < (2*R)*h := by positivity
  have hi := (cauchy_int hp).comp_sub_right ((min R (max 0 d))^2)
  have hx : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) (R^2)) :=
    integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  unfold band mass
  rw [integral_add hx (hi.const_mul _).integrableOn,setIntegral_const,
    Real.volume_real_Ioc_of_le (sq_nonneg _),sub_zero,smul_eq_mul,mul_one,
    integral_const_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => ?_)).trans (le_of_eq ?_)
  · unfold Angle.Sommerfeld.cauchy
    positivity
  rw [integral_sub_right_eq_self,cauchy_mass hp]

lemma peaked_mass (hd : δ ∈ Ioo (0:ℝ) π) (ha : 0 < a) (hR : 0 < R) (hh : 0 < h) :
    (∫ x, cap δ R a b (band R h d) x) ≤ a * mass R :=
  (cap_integral hd ha band_cont (band_pos hR hh)).trans
    (mul_le_mul_of_nonneg_left (band_integral hR hh) ha.le)

lemma flat_mass (hd : δ ∈ Ioo (0:ℝ) π) (ha : 0 < a) :
    (∫ x, cap δ R a b (fun _ => 1) x) ≤ a * R^2 := by
  refine (cap_integral hd ha continuous_const (fun _ => zero_le_one)).trans (le_of_eq ?_)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (sq_nonneg _),sub_zero,smul_eq_mul,mul_one]

end Polygon.Transfer.NormalForm.Sectors.Annulus

