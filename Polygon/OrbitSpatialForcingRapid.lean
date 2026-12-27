import Polygon.OrbitSpatialForcingLaunchL2
import Polygon.OrbitSpatialForcingTransport
import Polygon.OrbitSpatialForcingTail
import Polygon.OrbitSpatialWaveTubeMass

/-! # Uniform rapid Cauchy initialization for the planar filtered tube -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
open scoped SchwartzMap
variable {C : Cutoff} {h b α : ℝ}

open FourierTransform

set_option maxHeartbeats 500000 in
theorem planar_rapid (hr : 0 < r) (hc : Away C) (R : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let s := b*h^angleExponent m
      let w := tube x ξ s (by unfold s; positivity)
      let d := seed hr g hh x ξ
      ‖w.position (bandSeed hr hc g hh x ξ) 0 -
        planarFilter hc h s (w.position d)‖ ≤ M*h^q := by
  have hb' : 0 < b/8 := by positivity
  obtain ⟨A,hA,ha⟩ := seed_spatial hr R 1 g m 0 hb' q
  obtain ⟨k,hk⟩ := exists_nat_gt (q+1/2)
  obtain ⟨B,hB,hb''⟩ := signal_tail hc hb' k
  let G := ∫ η, ‖(𝓕 g : 𝓢(Plane,ℂ)) η‖
  have hG : 0 ≤ G := integral_nonneg fun _ => norm_nonneg _
  have hm := signalMass_nonneg hc
  refine ⟨(4*signalMass hc*A + 4*B*G)*√π,by positivity,?_⟩
  filter_upwards [ha,tube_scales m (show 0 < 2*b by positivity),scales hr]
    with h he hs h₀ hh x ξ hξ s w d
  have hs' : s+s ≤ 1 := by unfold s; linarith [hs.2]
  have hp : 0 < s := by unfold s; positivity
  have hα : 0 ≤ A*h^q := by positivity
  have hu := launch_L2 hc hr x ξ g hh hp hs' hα (by
    intro t ht y hy
    simpa only [norm_iteratedFDeriv_zero] using
      he hh x ξ hξ t (by linarith) y (by unfold s at hy; linarith))
  refine hu.trans ?_
  have hv := hb'' h hh (s/8) (by
    unfold s
    linarith [retained_scale m hb' (show h ∈ Ioc (0:ℝ) 1 from ⟨hh,h₀.2.1⟩)])
  let L := ∫ ζ, ‖d.F ζ‖
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hx : signalTail hc h (s/8) * L ≤ B*G*h^q := by
    refine (mul_le_mul hv (seed_mass hr g hh x ξ) hL (by positivity)).trans ?_
    have hw := Real.rpow_le_rpow_of_exponent_ge hh h₀.2.1 hk.le
    rw [Real.rpow_natCast,Real.rpow_add hh,←Real.sqrt_eq_rpow] at hw
    change B*h^k*(G*(√h)⁻¹) ≤ _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hB) (by positivity :
      0 ≤ G * (√h)⁻¹)).trans_eq ?_
    field_simp
  rw [mul_right_comm _ (√π)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change signalMass hc * _ + signalTail hc h (s/8) * (L+L+(L+L)) ≤ _
  linarith only [hx]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
