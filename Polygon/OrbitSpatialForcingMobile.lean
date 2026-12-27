import Polygon.OrbitSpatialForcingPaired
import Polygon.OrbitRouteMovingMesh

/-! # Uniform screened propagation along the actual near-regular polygon arc -/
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
theorem mobile_screen_packet (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    (g : 𝓢(Plane,ℂ)) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∃ hF : F.Ready z,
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
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F' ∈ U,
        let u := view K z c j (Coherent.Moving.packet g hh x ξ)
        let b := β • fold (room K) z l (Coherent.Moving.packet F' hh y (‖ξ‖ • e))
        ‖((F.place z hF).A.m a).multiplier ((F.place z hF).passes Z hc hd K h S i u) - b‖ ≤ M*h^q ∧
        ‖((F.place z hF).A.m a).multiplier (ContinuousLinearMap.adjoint ((F.place z hF).passes Z hc hd K h S i)
          (mirrorWave u)) - mirrorWave b‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ := screen_paired_packet F.G hz hc hd i hr hσ hB g m q
  refine ⟨U,M,hU,hM,?_⟩
  have hN : ∀ᶠ z in 𝓝 (0:space N), z ∈ Metric.closedBall (0:space N) d :=
    Metric.closedBall_mem_nhds _ hd'
  filter_upwards [hm,along_arc X (near_tables h₅ hR),along_arc X F.ready,
      along_arc X hN] with h he ht hf hv hh τ hτ z K
  refine ⟨hf τ hτ,?_⟩
  exact he hh K z (hv τ hτ) (ht τ hτ)

end Polygon.Transfer.NormalForm.Sectors.Mesh
