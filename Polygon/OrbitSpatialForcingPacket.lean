import Polygon.OrbitSpatialForcingBudget
import Polygon.OrbitSpatialForcingRemainder
import Polygon.OrbitSpatialWaveTubeBridge
import Polygon.OrbitRouteFollowBound

/-! # Rapid single-pass propagation of a true packet on a retained polygonal ray

The input may start on a wall or on the opposite sheet. The outgoing packet
has a uniformly bounded Schwartz profile, and its direction obeys the terminal
phase separation estimate even on the adjacent reflection charts. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

set_option maxHeartbeats 1000000 in
theorem pass_packet (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    (g : 𝓢(Plane,ℂ)) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ (K : Body) (z : space N), Arena z K →
      Transport z K r (h^angleExponent m) T x ξ →
      let ρ := min r 1 * h^angleExponent m / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ r*h^angleExponent m/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*h^angleExponent m/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∃ (β : ℂ) (G : 𝓢(Plane,ℂ)), ‖β‖ = 1 ∧ G ∈ U ∧
        ‖β • fold (room K) z l (Coherent.Moving.packet G hh y (‖ξ‖ • e)) -
          Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))‖ ≤ M*h^q := by
  intro T
  let H := (S.label i).bandpass_away hc hd
  have hδ : 0 < min r 1 / 128 := by positivity
  have ht : 0 ≤ T := (elapsed_pos S i).le
  obtain ⟨k,hk⟩ := exists_nat_gt (q+1/2)
  obtain ⟨M,A,D',hM,hA,hD,ha⟩ := pass_band_seed hz hc hd i hr hσ B g m k (q+1)
  obtain ⟨P₀,hP,hp⟩ := planar_rapid hσ H B g m hδ q
  obtain ⟨V₀,hV,hv⟩ := planar_velocity_rapid hσ H B g m hδ q
  obtain ⟨R₀,hR₀,hu⟩ := launch_remainder (n:=N) hσ g hM hk.le
  obtain ⟨L,_,hl⟩ := Y.steps_cap Z hc hd
  obtain ⟨U,E,hU,hE,he⟩ := band_packet_gap (n:=N) hσ H B T g m hδ q L
  have h₁ := signalMass_nonneg H
  have h₂ := signalMass_nonneg (momentum_away H)
  let J := T*(2*D')*T + (2*P₀ + signalMass H * (4*A)) +
      T*(2*V₀ + signalMass (momentum_away H) * (4*A)) + R₀
  refine ⟨U,J+E,hU,by unfold J; positivity,?_⟩
  filter_upwards [ha,hp,hv,he,tube_scales m hδ,Coherent.Moving.scales hr]
    with h hB hP' hV' hE' hs h₀ hh x ξ hξ K z hK hx ρ
  let s := min r 1 / 128 * h^angleExponent m
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨by unfold s; positivity,hs.2⟩
  obtain ⟨c,w,p,v,y,e,j,l,hJ,hw,hj,hl',hg,hd'⟩ := hB hh x ξ hξ K z hK hx
  obtain ⟨β,G,hβ,hG,hg'⟩ := hE' hh T (abs_of_nonneg ht).le x ξ hξ hJ hw
  refine ⟨c,w,p,v,y,e,j,l,hJ,hw,hj,hl',hg,β,G,hβ,hG,?_⟩
  have hr' := hu h ⟨hh,h₀.2.1⟩ s hs' x ξ K z c j hh hs'.1
  have hb := pass_budget H (show h ∈ Ioc (0:ℝ) 1 from ⟨hh,h₀.2.1⟩) hs' ht hA hD
    (hP' hh x ξ hξ) (hV' hh x ξ hξ) hr'
  rw [add_mul]
  exact (hg' j l (Y.passes Z hc hd K h S i) (hl (S.label i) K h)).trans
    (add_le_add (hd'.trans hb) le_rfl)

end Polygon.Transfer.NormalForm.Sectors.Mesh
