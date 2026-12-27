import Polygon.OrbitHexWaveSommerfeldSpatialDensity

/-! Integrate a single true frequency variable before integrating the
retarded time. The transform of the linear frequency weight is Schwartz. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open scoped FourierTransform SchwartzMap

variable (W : Slab) {C : Cutoff} (hc : Away C)

def moment {C : Cutoff} (hc : Away C) : 𝓢(ℝ,ℂ) :=
  HasCompactSupport.toSchwartzMap (f:=fun p => (p:ℂ) * ↑(C.chi 3 p))
    (HasCompactSupport.intro C.band.compact.isCompact fun p hp => by
      simp [Cutoff.chi,image_eq_zero_of_notMem_tsupport hp])
    (by
      apply ContDiff.mul
      · exact Complex.ofRealCLM.contDiff
      · exact Complex.ofRealCLM.contDiff.comp (smooth_chi hc))

def pulse (h t u : ℝ) : ℂ :=
  -(deriv W.χ u * signal hc ((u-t)/(2*π*h)) +
    (W.χ u * Complex.I / h) * (𝓕⁻ (moment hc)) ((u-t)/(2*π*h)))

lemma transform (f : 𝓢(ℝ,ℂ)) {h : ℝ} (hh : 0 < h) (t u : ℝ) :
    𝓕⁻ f ((u-t)/(2*π*h)) = ∫ p : ℝ, phase (p/h*(u-t)) * f p := by
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  simp only [Real.inner_apply,smul_eq_mul,← mul_assoc]
  apply integral_congr_ae
  filter_upwards with p
  rw [show p/h*(u-t) = 2*π*p*((u-t)/(2*π*h)) by field_simp]
  rfl

lemma integrable_wave (f : 𝓢(ℝ,ℂ)) (h t u : ℝ) :
    Integrable (fun p => phase (p/h*(u-t)) * f p) := by
  refine f.integrable.norm.mono' ?_ ?_
  · exact ((show Continuous (fun p => phase (p/h*(u-t))) by unfold phase; fun_prop).mul
      f.continuous).aestronglyMeasurable
  filter_upwards with p
  simp [norm_phase]

lemma pulse_eq {h : ℝ} (hh : 0 < h) (t u : ℝ) :
    pulse W hc h t u = ∫ p, (C.chi 3 p:ℂ) * (W.test h p t).weight u := by
  rw [pulse,signal,transform _ hh,transform _ hh,← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable_wave (test hc) h t u).const_mul _)
      ((integrable_wave (moment hc) h t u).const_mul _),← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  rw [Sector.Test.weight]
  change -(deriv W.χ u * (phase (p/h*(u-t)) * (C.chi 3 p:ℂ)) +
    W.χ u * Complex.I / h * (phase (p/h*(u-t)) * ((p:ℂ) * ↑(C.chi 3 p)))) =
      (C.chi 3 p:ℂ) * -deriv (fun x => W.χ x * phase (p/h*(x-t))) u
  rw [timed_derivative W.smooth,Complex.ofReal_div]
  ring

lemma pulse_cont (h t : ℝ) : Continuous (pulse W hc h t) := by
  have hd := W.smooth.continuous_deriv (by simp)
  have hu := W.smooth.continuous
  have hv := (signal hc).continuous
  have hp := (𝓕⁻ (moment hc)).continuous
  unfold pulse
  fun_prop

end Polygon.Hexagon.Packet.Spectral.Temporal
