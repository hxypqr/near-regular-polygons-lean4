import Polygon.OrbitSectorGaussian
import Polygon.OrbitSectorPolar
import Polygon.OrbitSectorRun

/-! # Gaussian initial data in Cartesian coordinates -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Construction

def azimuth (x : Plane) := arccos (-(x 1) / ‖x‖)

def data (ν β : ℝ) (x : Plane) :=
  sqrt 2 * sin (ν * azimuth x) * ‖x‖^ν * exp (-(β*‖x‖^2))

def pulse (ν β t : ℝ) (x : Plane) :=
  sqrt 2 * sin (ν * azimuth x) * ‖x‖^ν * (1/(1+4*β*t))^(ν+1) *
    exp (-(β*‖x‖^2)/(1+4*β*t))

lemma pulse_zero (ν β : ℝ) : pulse ν β 0 = data ν β := by
  ext x
  simp [pulse,data]

lemma pulse_half (ν β : ℝ) (x : Plane) :
    pulse ν β (1/2) x = evolved ν ‖x‖ (sqrt 2 * sin (ν*azimuth x)) β := by
  rw [pulse,evolved,show 4*β*(1/2) = 2*β by ring]

variable {δ ν β : ℝ}

lemma eval_norm (δ a : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖eval δ v a‖ = sqrt v := by
  exact (sqrt_sq (norm_nonneg _)).symm.trans (congrArg sqrt (point_norm _ hv))
  
lemma azimuth_eval (hd : δ ∈ Ioo 0 π) {a v : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hv : 0 < v) :
    azimuth (eval δ v a) = (π-δ)*a := by
  have hp := sub_pos.mpr hd.2
  rw [azimuth,eval_norm δ a hv.le,eval,point,xy_one,neg_neg,
    mul_div_cancel_left₀ _ (sqrt_pos_of_pos hv).ne',arccos_cos (mul_pos hp ha.1).le
      ((mul_lt_of_lt_one_right hp ha.2).le.trans (sub_le_self _ hd.1.le))]

lemma order_mul (hd : δ ∈ Ioo 0 π) (n : ℕ) :
    Angle.order (Angles.ratio δ) n * (π-δ) = (↑(n+1:ℕ):ℝ)*π := by
  have hp := sub_pos.mpr hd.2
  simp only [Angle.order,Angles.ratio,Nat.cast_add,Nat.cast_one,
    show 1-δ/π = (π-δ)/π by field_simp]
  field_simp

lemma wave_eval (hd : δ ∈ Ioo 0 π) (n : ℕ) {a v : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hv : 0 < v) :
    sqrt 2 * sin (Angle.order (Angles.ratio δ) n * azimuth (eval δ v a)) = basisFun n a := by
  rw [azimuth_eval hd ha hv,← mul_assoc,order_mul hd,basisFun,Square.Sine.wave]

lemma data_eval (hd : δ ∈ Ioo 0 π) (n : ℕ) {a v : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hv : 0 < v) :
    data (Angle.order (Angles.ratio δ) n) β (eval δ v a) =
      basisFun n a * v^(Angle.order (Angles.ratio δ) n/2) * exp (-(β*v)) := by
  rw [data,wave_eval hd n ha hv,eval_norm δ a hv.le,sq_sqrt hv.le,sqrt_eq_rpow,← rpow_mul hv.le,
    show (1:ℝ)/2 * Angle.order (Angles.ratio δ) n = Angle.order (Angles.ratio δ) n / 2 by ring]

/-- Propagation against ordinary scalar Gaussian initial data, on the plane. -/
def Propagation : Prop := ∀ δ ∈ Ioo 0 π, ∀ n k : ℕ,
  let ν := Angle.order (Angles.ratio δ) n
  let β := (k:ℝ)+1
  ∀ x ∈ cone δ, run δ (1/2) (data ν β) x = pulse ν β (1/2) x

lemma data_meas (ν β : ℝ) : Measurable (data ν β) := by
  unfold data azimuth
  fun_prop

lemma radial_decay (ν : ℝ) (hβ : 0 < β) :
    Tendsto (fun r : ℝ => r^ν * exp (-(β*r^2))) atTop (𝓝 0) := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν/2) β hβ).comp
    (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,neg_mul]
  rw [← rpow_natCast_mul hr.le]
  norm_num
  ring_nf

lemma radial_bound (hν : 1 ≤ ν) (hβ : 0 < β) :
    ∃ B : ℝ, ∀ r ≥ 0, r^ν * exp (-(β*r^2)) ≤ B := by
  let f := fun r : ℝ => r^ν * exp (-(β*r^2))
  have hc : Continuous f := (continuous_rpow_const (by linarith : 0 ≤ ν)).mul (by fun_prop)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((radial_decay ν hβ).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1,fun r hr => ?_⟩
  rcases le_total r R with h|h
  · exact ((le_norm_self _).trans (hB r ⟨hr,h⟩)).trans (le_max_left ..)
  exact (hR r h).le.trans (le_max_right ..)

lemma data_bound (hν : 1 ≤ ν) (hβ : 0 < β) : ∃ B : ℝ, ∀ x : Plane, ‖data ν β x‖ ≤ B := by
  obtain ⟨B,hB⟩ := radial_bound hν hβ
  refine ⟨sqrt 2 * B,fun x => ?_⟩
  rw [data,mul_assoc (_ * sin _),norm_mul,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_eq_abs,Real.norm_of_nonneg
      (by positivity : 0 ≤ ‖x‖^ν * exp (-(β*‖x‖^2)))]
  exact mul_le_mul (mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _))
    (hB _ (norm_nonneg _)) (by positivity) (sqrt_nonneg _)

theorem Propagation.modes (h : Propagation) : GaussianModes := by
  intro δ hd u hu n a ha k
  have hp := sub_pos.mpr hd.2
  have hx : eval δ u a ∈ cone δ :=
    point_mem hd ⟨mul_pos hp ha.1,mul_lt_of_lt_one_right hp ha.2⟩ hu
  have he := h δ hd n k _ hx
  dsimp only at he ⊢
  obtain ⟨B,hB⟩ := data_bound (Angle.order_one (Angle.ratio_one hd) n)
    (by positivity : 0 < (k:ℝ)+1)
  rw [pulse_half,wave_eval hd n ha hu,eval_norm δ a hu.le,run_cone,
    polar_integral hd (run_integrable hd (by norm_num) (data_meas _ _) hB _)] at he
  rw [← he]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [weighted,component]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  rw [data_eval hd n hb hv,circle]
  ring

theorem Propagation.classical (h : Propagation) : ClassicalPolygon := h.modes.classical

end CornerRate.Sector
end Polygon
