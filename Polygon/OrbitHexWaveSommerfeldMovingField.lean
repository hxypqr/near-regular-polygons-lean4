import Polygon.OrbitHexWaveSommerfeldMovingSynthesis

/-! Identify the classical solution with the L² packet in moving coordinates. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


private lemma shuffle {a b c d f : ℂ} (e : ℂ) (h : a*(b*c) = d*f) :
    b*e*(a*c) = d*(e*f) := by linear_combination e*h

theorem seed_field (hr : 0 < r) (a : Frame r R) (g : 𝓢(Plane, ℂ)) (hh : 0 < h)
    (T : ℝ) (hs : a.s = 2*π*√h) (ht : a.t = -T*(2*π)^2) (x y : Plane) :
    (seed hr g hh x a.ξ).field T y =
      phase (-T*‖a.ξ‖/h) * state (a.envelope hr g) h (center x a.ξ T) a.ξ y := by
  rw [Data.field,Frame.envelope,←synthesis (a.cut hr (𝓕 g)) hh,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ζ
  rw [Data.angular,phase_add]
  have hc : ⇑(a.cut hr (𝓕 g)) = (fun η =>
      symbol hr a.ξ (2*π*√h) (-T*(2*π)^2) η * (𝓕 g) η) := by
    rw [←hs,←ht]
    rfl
  rw [hc]
  exact shuffle _ (moving_multiplier hr hh a.band.1 T x ζ (𝓕 g : 𝓢(Plane, ℂ)))

theorem seed_ae (hr : 0 < r) (a : Frame r R) (g : 𝓢(Plane, ℂ)) (hh : 0 < h)
    (T : ℝ) (hs : a.s = 2*π*√h) (ht : a.t = -T*(2*π)^2) (x : Plane) :
    ∀ᵐ y ∂volume, localized hr h a.ξ (wave T (packet g hh x a.ξ)) y =
      (seed hr g hh x a.ξ).field T y := by
  rw [localized_wave hr a g hh T hs ht]
  filter_upwards [Lp.coeFn_smul (phase (-T*‖a.ξ‖/h))
    (packet (a.envelope hr g) hh (center x a.ξ T) a.ξ),
    packet_ae (a.envelope hr g) hh (center x a.ξ T) a.ξ] with y he hs'
  rw [he,Pi.smul_apply,hs',smul_eq_mul,seed_field hr a g hh T hs ht]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

