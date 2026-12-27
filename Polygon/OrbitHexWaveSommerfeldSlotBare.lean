import Polygon.OrbitHexWaveSommerfeldTemporalFourier

/-! The bare aperture response is a physical retarded kernel tested
against a scalar exponential and its differentiated cutoff. Its
frequency dependence is smooth even on grazing angular sheets. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open scoped ContDiff FourierTransform

variable (W : Slab) {δ : ℝ} (x y : Plane)

def bare (W : Slab) (δ : ℝ) (x y : Plane) (h t p : ℝ) : ℂ :=
  ∫ u in Ioc W.lo W.hi,
    -(deriv W.χ u + W.χ u * ((↑(p/h):ℂ) * Complex.I)) *
      phase (p/h*(u-t)) * (Sector.retardedPair δ x y u:ℂ)

lemma bare_eq (δ h t p : ℝ) :
    bare W δ x y h t p = (W.test h p t).weakKernel δ x y := by
  change _ = ∫ u in Ioc W.lo W.hi,
    -deriv (fun v => W.χ v * phase (p/h*(v-t))) u * (Sector.retardedPair δ x y u:ℂ)
  apply integral_congr_ae
  filter_upwards with u
  rw [timed_derivative W.smooth]
  ring

def channel (δ : ℝ) (f : ℝ → ℂ) (h t p : ℝ) :=
  (𝓕 (material W x y δ f)) (-(p/h)/(2*π)) * phase (-(p/h)*t)

lemma channel_smooth (hd : δ ∈ Ioo 0 π) {f : ℝ → ℂ} (hf : Continuous f) (h t : ℝ) :
    ContDiff ℝ ∞ (channel W x y δ f h t) := by
  have hm := material_smooth W x y hd hf
  unfold channel phase
  have hr : ContDiff ℝ ∞ (Complex.ofReal) := Complex.ofRealCLM.contDiff
  fun_prop

lemma bare_channel (hd : δ ∈ Ioo 0 π) (h t p : ℝ) :
    bare W δ x y h t p =
      -(channel W x y δ (deriv W.χ) h t p +
       ((↑(p/h):ℂ)*Complex.I) * channel W x y δ W.χ h t p) := by
  have hi {f : ℝ → ℂ} (hf : Continuous f) :
      IntegrableOn (fun u => phase (p/h*(u-t)) * (f u * (Sector.retardedPair δ x y u:ℂ)))
        (Ioc W.lo W.hi) := by
    have he : IntegrableOn (fun u => f u * (Sector.retardedPair δ x y u:ℂ)) (Ioc W.lo W.hi) :=
      (integrable_indicator_iff measurableSet_Ioc).mp (material_integrable W x y hd hf)
    have hp : Continuous (fun u => phase (p/h*(u-t))) := by unfold phase; fun_prop
    refine he.norm.mono' (hp.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul,norm_phase,one_mul]
  unfold channel
  rw [material_eq,material_eq,← integral_const_mul,
    ← integral_add (hi (W.smooth.continuous_deriv (by simp))) ((hi W.smooth.continuous).const_mul _),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with u
  ring

theorem bare_smooth (hd : δ ∈ Ioo 0 π) (h t : ℝ) :
    ContDiff ℝ ∞ (bare W δ x y h t) := by
  have ha := channel_smooth W x y hd (W.smooth.continuous_deriv (by simp)) h t
  have hb := channel_smooth W x y hd W.smooth.continuous h t
  rw [show bare W δ x y h t = _ from funext (bare_channel W x y hd h t)]
  have hr : ContDiff ℝ ∞ (Complex.ofReal) := Complex.ofRealCLM.contDiff
  fun_prop

end Polygon.Hexagon.Packet.Spectral.Temporal

