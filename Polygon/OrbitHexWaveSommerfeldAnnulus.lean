import Polygon.OrbitHexWaveSommerfeldStrictSupport
import Polygon.OrbitSectorRays
import Polygon.OrbitSectorPolar

/-! Polar integration for angular windows of arbitrary centers. The radial variable
is the squared radius, so the polar Jacobian is constant. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate CornerRate.Sector
open CornerRate.Angle.Sommerfeld
variable {δ R a b h d C : ℝ}

def tube (δ R a b : ℝ) : Set Plane :=
  (Sector.cone δ ∩ closedBall 0 R) ∩ azimuth ⁻¹' Icc (b-a) (b+a)

lemma tube_meas : MeasurableSet (tube δ R a b) :=
  ((cone_open δ).measurableSet.inter measurableSet_closedBall).inter
    (azimuth_meas measurableSet_Icc)

def cap (δ R a b : ℝ) (f : ℝ → ℝ) (x : Plane) :=
  (tube δ R a b).indicator (fun y => f (‖y‖^2)) x

variable {f : ℝ → ℝ}

lemma cap_integrable (hf : Continuous f) : Integrable (cap δ R a b f) := by
  have hc : Continuous (fun y : Plane => f (‖y‖^2)) := by fun_prop
  exact (integrable_indicator_iff tube_meas).mpr
    ((hc.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set
      (fun _ hx => hx.1.2))

lemma cap_nonneg (hf : ∀ v, 0 ≤ f v) (x : Plane) : 0 ≤ cap δ R a b f x :=
  indicator_nonneg (fun y _ => hf (‖y‖^2)) _

private lemma angular_mass (hd : δ ∈ Ioo (0:ℝ) π) (ha : 0 < a)
    (hf : ∀ v, 0 ≤ f v) {v : ℝ} (hv : 0 < v) :
    (∫ q, cap δ R a b f (eval δ v q) ∂unit) ≤
      2*a/(π-δ) * (Ioc 0 (R^2)).indicator f v := by
  let J := Icc ((b-a)/(π-δ)) ((b+a)/(π-δ))
  let c := (Ioc 0 (R^2)).indicator f v
  have hp := sub_pos.mpr hd.2
  have hc : 0 ≤ c := indicator_nonneg (fun x _ => hf x) _
  have hi : Integrable (J.indicator (fun _ => c)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  have hn : ∀ᵐ q ∂volume, 0 ≤ J.indicator (fun _ => c) q :=
    .of_forall (fun _ => indicator_nonneg (fun _ _ => hc) _)
  have hm : (∫ q, J.indicator (fun _ => c) q) = 2*a/(π-δ) * c := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hp.le)]
    ring
  rw [←hm]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => cap_nonneg hf _)
    (hi.integrableOn (s:=Ioo (0:ℝ) 1)) ?_).trans (setIntegral_le_integral hi hn)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  change cap δ R a b f (eval δ v q) ≤ J.indicator (fun _ => c) q
  by_cases he : eval δ v q ∈ tube δ R a b
  · have hq' : (π-δ)*q ∈ Icc (0:ℝ) π :=
      ⟨mul_nonneg hp.le hq.1.le,(mul_le_of_le_one_right hp.le hq.2.le).trans
        (sub_le_self _ hd.1.le)⟩
    have h₁ := he.2
    rw [Set.mem_preimage,eval,point_azimuth hq' hv] at h₁
    have hj : q ∈ J := ⟨(div_le_iff₀ hp).mpr (by rw [mul_comm];exact h₁.1),
      (le_div_iff₀ hp).mpr (by rw [mul_comm];exact h₁.2)⟩
    have hv' : ‖eval δ v q‖^2 = v := Sector.point_norm _ hv.le
    have hr : ‖eval δ v q‖ ≤ R := by simpa using mem_closedBall.mp he.1.2
    have hv'' : v ∈ Ioc 0 (R^2) := ⟨hv,hv'.symm.le.trans
      (pow_le_pow_left₀ (norm_nonneg _) hr 2)⟩
    rw [cap,indicator_of_mem he,indicator_of_mem hj,hv']
    exact (indicator_of_mem hv'' f).symm.le
  rw [cap,indicator_of_notMem he]
  exact indicator_nonneg (fun _ _ => hc) _

lemma cap_integral (hd : δ ∈ Ioo (0:ℝ) π) (ha : 0 < a)
    (hc : Continuous f) (hf : ∀ v, 0 ≤ f v) :
    (∫ x, cap δ R a b f x) ≤ a * ∫ v in Ioc (0:ℝ) (R^2), f v := by
  have hp := sub_pos.mpr hd.2
  have hi : Integrable ((Ioc (0:ℝ) (R^2)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have he : (Sector.cone δ).indicator (cap δ R a b f) = cap δ R a b f :=
    by
      funext x
      by_cases hx : x ∈ Sector.cone δ
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx,cap,indicator_of_notMem (show x ∉ tube δ R a b from fun h => hx h.1.1)]
  have h₀ : (∫ x, cap δ R a b f x) = ∫ x in Sector.cone δ, cap δ R a b f x := by
    rw [←integral_indicator (cone_open δ).measurableSet,he]
  rw [h₀,polar_integral hd (cap_integrable hc)]
  have h₁ : (∫ v in Ioi (0:ℝ), ∫ q, cap δ R a b f (eval δ v q) ∂unit) ≤
      ∫ v in Ioi (0:ℝ), 2*a/(π-δ) * (Ioc 0 (R^2)).indicator f v := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      integral_nonneg fun _ => cap_nonneg hf _) (hi.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using angular_mass hd ha hf hv
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (π-δ)/2)).trans (le_of_eq ?_)
  rw [integral_const_mul,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc 0 (R^2) ⊆ Ioi (0:ℝ) from fun _ h => h.1)]
  field_simp

end Polygon.Transfer.NormalForm.Sectors.Annulus

