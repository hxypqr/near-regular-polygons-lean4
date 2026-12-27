import Polygon.OrbitSpatialForcingGated
import Polygon.OrbitRouteLiftedGaps

/-! # The actual angular screen gives either a phase gap on the entire band or rapid propagation through the gate -/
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
theorem screen_gated_packet (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    (g : 𝓢(Plane,ℂ)) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, NearTable z K →
      ∀ (a : Fin N) (J : ℝ), T ≤ J → ∀ x ξ : Plane,
      let γ := h^angleExponent m
      (∀ p ∈ K.pts, r ≤ dist p (point (a+1) z) →
        (angleScreen z a J γ).f p ≠ 1 → dist p x ≤ √h → ∀ κ ∈ Icc σ B,
        σ*γ*(1+‖ξ‖)/(129*(1+B)) ≤
          ‖fderiv ℝ (Angular.phase x ξ (point (a+1) z) (-κ)) p‖) ∨
      (σ/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*B ∧
      let ρ := min (r/2) 1 * γ / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ (r/2)*γ/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*γ/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F ∈ U,
        ‖(G.m z a).multiplier
          (Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))) -
          β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    pass_gated_packet G hz hc hd i (half_pos hr) (half_pos hσ) (2*B) g m q
  refine ⟨U,M,hU,hM,d,hd',?_⟩
  filter_upwards [hm,Coherent.clearance m (lt_min hr zero_lt_one),
    tube_scales m zero_lt_one] with h he hδ h₀ hh K z hzz hK a J hJ x ξ γ
  have hp : γ ∈ Ioc (0:ℝ) 1 := ⟨by unfold γ; positivity,by simpa [γ] using h₀.2⟩
  let V := {p : Plane | r ≤ dist p (point (a+1) z)}
  have hb := (angleScreen_spec z a J hp.1).band_cases hK
    (show T ∈ Icc 0 J from ⟨(elapsed_pos S i).le,hJ⟩) hr hp
    (show ∀ p ∈ V, r ≤ dist p (point (a+1) z) from fun _ hp => hp) hδ
  rcases hb σ B hσ hB x ξ with hf|⟨h₁,h₂,ht⟩
  · exact Or.inl (fun p h₁ h₂ => hf p h₂ h₁)
  exact Or.inr ⟨h₁,h₂,he hh x ξ ⟨h₁.le,h₂⟩ K z hzz hK.toArena ht⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
