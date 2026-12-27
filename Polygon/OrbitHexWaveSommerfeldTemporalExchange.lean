import Polygon.OrbitHexWaveSommerfeldTemporalPulse

/-! Absolute Fubini for the p and u variables of the retarded sector
distribution. This identity does not discard angular transition rays. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open CornerRate.Angle.Sommerfeld

variable (W : Slab) {C : Cutoff} (hc : Away C) {δ : ℝ}

def response (δ : ℝ) (x y : Plane) (h t : ℝ) : ℝ → ℂ :=
  (Ioc W.lo W.hi).indicator (fun u =>
    (2*π*h)⁻¹ • (pulse W hc h t u * (Sector.retardedPair δ x y u : ℂ)))

lemma exchange (hd : δ ∈ Ioo 0 π) (x y : Plane) (h t : ℝ) :
    Integrable (fun z : ℝ × ℝ => (C.chi 3 z.1:ℂ) *
      ((W.test h z.1 t).weight z.2 * (Sector.retardedPair δ x y z.2 : ℂ)))
      (volume.prod (volume.restrict (Ioc W.lo W.hi))) := by
  obtain ⟨M,_,hm⟩ := W.weight_bound
  let F (p : ℝ) := ‖C.chi 3 p‖ * (M*(1+|p/h|))
  have hC : HasCompactSupport (C.chi 3) := C.band.compact.mul_right
  have hf : Continuous F := (Region.density_chi_cont C).norm.mul (by fun_prop)
  have hi : Integrable F := hf.integrable_of_hasCompactSupport hC.norm.mul_right
  have hj := (Sector.Test.integrable hd x y).mono_set (show Ioc W.lo W.hi ⊆ Ioi (0:ℝ)
    from fun _ hu => W.pos.trans hu.1)
  refine (hi.mul_prod hj.abs).mono' ?_ ?_
  · have hw : Measurable (fun z : ℝ × ℝ => (W.test h z.1 t).weight z.2) :=
      (derivative_meas W.smooth (measurable_fst.div_const h) measurable_snd t).neg
    exact ((Complex.continuous_ofReal.measurable.comp
        ((Region.density_chi_cont C).measurable.comp measurable_fst)).mul
      (hw.mul (Complex.continuous_ofReal.measurable.comp
        (Sector.retarded_pair_meas hd measurable_const measurable_const measurable_snd)))).aestronglyMeasurable
  · have hz : ∀ᵐ z ∂((volume : Measure ℝ).prod
        (volume.restrict (Ioc W.lo W.hi))), z.2 ∈ Ioc W.lo W.hi :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hz] with z hz
    have hp := W.pos.trans hz.1
    change ‖(C.chi 3 z.1:ℂ) * ((W.test h z.1 t).weight z.2 *
      (Sector.retardedPair δ x y z.2 : ℂ))‖ ≤ F z.1 * |testing 1 z.2 * Sector.retardedPair δ x y z.2|
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs
      (Sector.retardedPair δ x y z.2),abs_mul,abs_of_pos
        (show 0 < testing 1 z.2 by unfold testing; positivity)]
    unfold F
    rw [mul_assoc ‖C.chi 3 z.1‖,← mul_assoc (M * _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hm h z.1 t z.2 hz) (abs_nonneg _)) (norm_nonneg _)

theorem waveKernel_eq (hd : δ ∈ Ioo 0 π) (x y : Plane) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Region.waveKernel W C h t δ id x y = ∫ u, response W hc δ x y h t u := by
  rw [Region.waveKernel,response,integral_indicator measurableSet_Ioc,integral_smul]
  apply congrArg (fun z : ℂ => (2*π*h)⁻¹ • z)
  let F (p u : ℝ) := (C.chi 3 p:ℂ) * ((W.test h p t).weight u *
    (Sector.retardedPair δ x y u:ℂ))
  refine Eq.trans (integral_congr_ae ?_) ((integral_integral_swap (f:=F)
    (exchange W (C:=C) hd x y h t)).trans (integral_congr_ae ?_))
  · filter_upwards with p
    unfold F
    rw [integral_const_mul]
    rfl
  filter_upwards with u
  rw [pulse_eq W hc hh,← integral_mul_const]
  simp [F,mul_assoc]

end Polygon.Hexagon.Packet.Spectral.Temporal
