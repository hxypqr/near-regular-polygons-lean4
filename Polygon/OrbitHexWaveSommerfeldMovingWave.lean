import Polygon.OrbitHexWaveSommerfeldMovingTranslate

/-! The L² half-wave and its frequency-localized moving packet. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


def propagator (T : ℝ) : FilterMask where
  f ζ := phase (-2*π*T*‖ζ‖)
  measurable := (phase_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable
  bounded := Eventually.of_forall fun ζ => (norm_phase _).le

/-- Forward free half-wave in the physical plane, with Fourier frequencies in cycles. -/
def wave (T : ℝ) (f : Ambient) : Ambient :=
  𝓕⁻ ((propagator T).clip (𝓕 f))

def selector (hr : 0 < r) (h : ℝ) (ξ : Plane) : FilterMask where
  f ζ := mask hr (2*π*√h) (relative h ξ ζ)
  measurable := ((mask_smooth hr _).continuous.comp (by unfold relative; fun_prop)).aestronglyMeasurable
  bounded := Eventually.of_forall fun ζ => mask_norm _ _ _

def localized (hr : 0 < r) (h : ℝ) (ξ : Plane) (f : Ambient) : Ambient :=
  𝓕⁻ ((selector hr h ξ).clip (𝓕 f))

lemma wave_spec (T : ℝ) (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ : Plane) :
    ∀ᵐ ζ ∂volume, 𝓕 (wave T (packet g hh x ξ)) ζ =
      phase (-2*π*T*‖ζ‖) * spectrum (𝓕 g : 𝓢(Plane, ℂ)) h x ξ ζ := by
  rw [wave,fourier_fourierInv_eq]
  filter_upwards [(propagator T).clip_ae (𝓕 (packet g hh x ξ)),fourier_packet g hh x ξ]
    with ζ he hz
  rw [he,hz]
  rfl

lemma localized_spec (hr : 0 < r) (h : ℝ) (ξ : Plane) (f : Ambient) :
    ∀ᵐ ζ ∂volume, 𝓕 (localized hr h ξ f) ζ =
      mask hr (2*π*√h) (relative h ξ ζ) * 𝓕 f ζ := by
  rw [localized,fourier_fourierInv_eq]
  exact (selector hr h ξ).clip_ae _

theorem localized_wave (hr : 0 < r) (a : Frame r R) (g : 𝓢(Plane, ℂ)) (hh : 0 < h)
    (T : ℝ) (hs : a.s = 2*π*√h) (ht : a.t = -T*(2*π)^2) (x : Plane) :
    localized hr h a.ξ (wave T (packet g hh x a.ξ)) =
      phase (-T*‖a.ξ‖/h) • packet (a.envelope hr g) hh (center x a.ξ T) a.ξ := by
  suffices ∀ u v : Ambient, 𝓕 u = 𝓕 v → u = v by
    apply this
    rw [fourier_smul]
    apply Lp.ext
    filter_upwards [localized_spec hr h a.ξ (wave T (packet g hh x a.ξ)),
      wave_spec T g hh x a.ξ,Lp.coeFn_smul (phase (-T*‖a.ξ‖/h))
      (𝓕 (packet (a.envelope hr g) hh (center x a.ξ T) a.ξ)),
      fourier_packet (a.envelope hr g) hh (center x a.ξ T) a.ξ] with ζ he hu hs' hv
    rw [he,hu,hs',Pi.smul_apply,hv,Frame.envelope,fourier_fourierInv_eq,
      moving_multiplier hr hh a.band.1]
    change _ = _ * spectrum (fun η => symbol hr a.ξ a.s a.t η * (𝓕 g) η) _ _ _ _
    rw [hs,ht]
  intro u v huv
  exact (fourierInv_fourier_eq u).symm.trans
    ((congrArg (fun x : Ambient => 𝓕⁻ x) huv).trans (fourierInv_fourier_eq v))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

