import Polygon.OrbitSpatialForcingPlanar
import Polygon.OrbitSpatialForcingTransport

/-! # Single-pass estimate on every retained ray for the actual moving seed -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

set_option maxHeartbeats 800000 in
theorem pass_seed (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    (g : 𝓢(Plane,ℂ)) (m k : ℕ) (q : ℝ) :
    let T := elapsed P S i
    let H := (S.label i).bandpass_away hc hd
    ∃ M A : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ (K : Body) (z : space N), Arena z K →
      Transport z K r (h^angleExponent m) T x ξ →
      let ρ := min r 1 * h^angleExponent m / 64
      let s := min r 1 / 128 * h^angleExponent m
      let W := tube x ξ s (by unfold s; positivity)
      let b := W.position (seed hσ g hh x ξ)
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ r*h^angleExponent m/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*h^angleExponent m/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∀ (u a : ℝ → Ambient) (ε : ℝ),
      (∀ t ∈ Icc (0:ℝ) T, TubeJet u a t (center x ξ t) s ε) →
      let f := view K z c j (b 0)
      ‖view K z (c++w) l (u T) - Y.passes Z hc hd K h S i f‖ ≤
        T*(2*ε)*T +
        (2*‖u 0 - planarFilter H h s b‖ + signalMass H * (4*s^2*(A*h^q))) +
        T*(2*‖a 0 - (-Complex.I / (h:ℂ)) • planarFilter (momentum_away H) h s b‖ +
          (1/h)*(signalMass (momentum_away H) * (4*s^2*(A*h^q)))) + M*h^k*‖f‖ := by
  intro T H
  have hδ : 0 < min r 1 / 128 := by positivity
  obtain ⟨M,hM,hp⟩ := pass_planar hz hc hd i hδ k
  obtain ⟨A,hA,he⟩ := tube_jets hσ B 1 g m hδ q
  refine ⟨M,A,hM,hA,?_⟩
  filter_upwards [he,tube_scales m hδ,Coherent.Moving.scales hr]
    with h ha hb h₀ hh x ξ hξ K z hK ht ρ s W b
  obtain ⟨c,w,p,v,y,e,j,l,J,hw,hj,hl,hf,hg⟩ := Coherent.Moving.retained hK ht
  refine ⟨c,w,p,v,y,e,j,l,J,hw,hj,hl,hg,?_⟩
  intro u a ε hu f
  have hs : 0 < s := by unfold s; positivity
  have hs' : s+s ≤ ρ := by unfold s ρ; linarith
  have hh' : h ∈ Ioc (0:ℝ) 1 := ⟨hh,h₀.2.1⟩
  exact hp K h hh s (retained_scale m hδ hh') b (W.velocity (seed hσ g hh x ξ))
    u a z hK ε (A*h^q) s ρ hs hs' J hw hf hj hl
    (fun t ht' => ha hh x ξ hξ t (ht'.trans hb.2)) hu

end Polygon.Transfer.NormalForm.Sectors.Mesh
