import Polygon.OrbitSpatialForcingPacket
import Polygon.OrbitSpatialFamilyRayFrame

/-! # Uniform error at a prescribed reflected passage and prescribed frame -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

set_option maxHeartbeats 1450000 in
theorem pass_packet_for (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    (g : 𝓢(Plane,ℂ)) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ (K : Body) (z : space N), Arena z K →
      let ρ := min r 1 * h^angleExponent m / 64
      ∀ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ t ∈ Icc (0:ℝ) T, ∃ u F v', PhysicalSweep z K p v t u F v' ∧ FlatDisk z K F ρ) →
      ∀ a : Frame σ (scaleBound B T), a.ξ = ξ → a.s = 2*π*√h → a.t = -T*(2*π)^2 →
      let E := Shear.Path.iso z (c++w)
      let β := (-1:ℂ)^(c++w).length * (Hexagon.Packet.phase (-T*‖ξ‖/h) * offset E h ξ)
      let G := rotate E (a.filtered hσ ((S.label i).bandpass_away hc hd) g)
      ‖β • fold (room K) z l (Coherent.Moving.packet G hh y (‖ξ‖ • e)) -
        Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))‖ ≤ M*h^q := by
  intro T
  let H := (S.label i).bandpass_away hc hd
  have hδ : 0 < min r 1 / 128 := by positivity
  have ht : 0 ≤ T := (elapsed_pos S i).le
  obtain ⟨k,hk⟩ := exists_nat_gt (q+1/2)
  obtain ⟨M,hM,ha⟩ := pass_planar hz hc hd i hδ k
  obtain ⟨A,hA,hb⟩ := tube_jets hσ B 1 g m hδ (q+1)
  obtain ⟨D',hD,hb'⟩ := band_tube_jets hσ H B T g m hδ (q+1)
  obtain ⟨P₀,hP,hp⟩ := planar_rapid hσ H B g m hδ q
  obtain ⟨V₀,hV,hv⟩ := planar_velocity_rapid hσ H B g m hδ q
  obtain ⟨R₀,hR₀,hu⟩ := launch_remainder (n:=N) hσ g hM hk.le
  obtain ⟨L,_,hl⟩ := Y.steps_cap Z hc hd
  obtain ⟨E,hE,he⟩ := band_packet_gap_for (n:=N) hσ H B T g m hδ q L
  have h₁ := signalMass_nonneg H
  have h₂ := signalMass_nonneg (momentum_away H)
  let J := T*(2*D')*T + (2*P₀ + signalMass H * (4*A)) +
      T*(2*V₀ + signalMass (momentum_away H) * (4*A)) + R₀
  refine ⟨J+E,by unfold J; positivity,?_⟩
  filter_upwards [hb,hb',hp,hv,he,tube_scales m hδ,Coherent.Moving.scales hr]
    with h hB hB' hP' hV' hE' hs h₀ hh x ξ hξ K z hK ρ c w p v y e j l hJ hw hj hl' hf a ha₁ ha₂ ha₃
  let s := min r 1 / 128 * h^angleExponent m
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨by unfold s; positivity,hs.2⟩
  have hp' : s+s ≤ ρ := by unfold s ρ; linarith
  have hh' : h ∈ Ioc (0:ℝ) 1 := ⟨hh,h₀.2.1⟩
  let W := tube x ξ s hs'.1
  let b := seed hσ g hh x ξ
  let d := bandSeed hσ H g hh x ξ
  have hd' := ha K h hh s (retained_scale m hδ hh') (W.position b) (W.velocity b)
    (W.position d) (W.velocity d) z hK (D'*h^(q+1)) (A*h^(q+1)) s ρ hs'.1 hp' hJ hw hf hj hl'
    (fun t ht' => hB hh x ξ hξ t (ht'.trans hs.2))
    (fun t ht' => hB' hh x ξ hξ t ((abs_of_nonneg ht'.1).le.trans ht'.2))
  have hg' := (hE' hh T (abs_of_nonneg ht).le x ξ hξ hJ hw a ha₁ ha₂ ha₃).2
  have hr' := hu h ⟨hh,h₀.2.1⟩ s hs' x ξ K z c j hh hs'.1
  have hb := pass_budget H (show h ∈ Ioc (0:ℝ) 1 from ⟨hh,h₀.2.1⟩) hs' ht hA hD
    (hP' hh x ξ hξ) (hV' hh x ξ hξ) hr'
  rw [add_mul]
  exact (hg' j l (Y.passes Z hc hd K h S i) (hl (S.label i) K h)).trans
    (add_le_add (hd'.trans hb) le_rfl)

end Polygon.Transfer.NormalForm.Sectors.Mesh
