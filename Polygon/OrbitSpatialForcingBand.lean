import Polygon.OrbitSpatialForcingSeed
import Polygon.OrbitSpatialWaveTubeBandJets

/-! # Filtered physical pass with explicit planar errors and no wave hypotheses -/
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
theorem pass_band_seed (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    (g : 𝓢(Plane,ℂ)) (m k : ℕ) (q : ℝ) :
    let T := elapsed P S i
    let H := (S.label i).bandpass_away hc hd
    ∃ M A D : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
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
      let d := bandSeed hσ H g hh x ξ
      let u := W.position d
      let a := W.velocity d
      let f := view K z c j (b 0)
      ‖view K z (c++w) l (u T) - Y.passes Z hc hd K h S i f‖ ≤
        T*(2*(D*h^q))*T +
        (2*‖u 0 - planarFilter H h s b‖ + signalMass H * (4*s^2*(A*h^q))) +
        T*(2*‖a 0 - (-Complex.I / (h:ℂ)) • planarFilter (momentum_away H) h s b‖ +
          (1/h)*(signalMass (momentum_away H) * (4*s^2*(A*h^q)))) + M*h^k*‖f‖ := by
  intro T H
  have hδ : 0 < min r 1 / 128 := by positivity
  obtain ⟨M,A,hM,hA,hp⟩ := pass_seed hz hc hd i hr hσ B g m k q
  obtain ⟨D,hD',he⟩ := band_tube_jets hσ H B T g m hδ q
  refine ⟨M,A,D,hM,hA,hD',?_⟩
  filter_upwards [hp,he] with h ha hb hh x ξ hξ K z hK ht ρ s W b
  obtain ⟨c,w,p,v,y,e,j,l,J,hw,hj,hl,hg,ha'⟩ := ha hh x ξ hξ K z hK ht
  refine ⟨c,w,p,v,y,e,j,l,J,hw,hj,hl,hg,?_⟩
  intro d u a f
  exact ha' u a (D*h^q) (fun t ht' =>
    hb hh x ξ hξ t ((abs_of_nonneg ht'.1).le.trans ht'.2))

end Polygon.Transfer.NormalForm.Sectors.Mesh
