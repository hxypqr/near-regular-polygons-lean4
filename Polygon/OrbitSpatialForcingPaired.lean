import Polygon.OrbitSpatialForcingScreen
import Polygon.OrbitSpatialWaveReverse

/-! # Forward and adjoint propagation through the same real terminal gate -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

lemma mirror_gate (G : EvenFamily hn hR Y.A) (z : space N) (a : Fin Y.A.count) (u : Ambient) :
    (G.m z a).multiplier (mirrorWave u) = mirrorWave ((G.m z a).multiplier u) := by
  change (G.m z a).clip (mirrorWave u) = mirrorWave ((G.m z a).clip u)
  apply Lp.ext
  filter_upwards [(G.m z a).clip_ae (mirrorWave u),mirror_ae u,
    mirror_ae ((G.m z a).clip u),(G.m z a).clip_ae u] with p h₁ h₂ h₃ h₄
  obtain ⟨r,_,hr⟩ := G.values z a p
  rw [h₁,h₂,h₃,h₄,hr,map_mul,Complex.conj_ofReal]

lemma adjoint_gate_gap (G : EvenFamily hn hR Y.A) (z : space N) (a : Fin Y.A.count)
    (Z : Slab) (hc : Away C) (hd : Away D) (K : Body) (h : ℝ)
    (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) (u v : Ambient) :
    ‖(G.m z a).multiplier (ContinuousLinearMap.adjoint (Y.passes Z hc hd K h S i)
        (mirrorWave u)) - mirrorWave v‖ =
    ‖(G.m z a).multiplier (Y.passes Z hc hd K h S i u) - v‖ := by
  rw [pass_reverse,mirror_twice,mirror_gate G,← mirror_sub,mirror_norm]

set_option maxHeartbeats 1000000 in
theorem screen_paired_packet (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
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
        let u := view K z c j (Coherent.Moving.packet g hh x ξ)
        let b := β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))
        ‖(G.m z a).multiplier (Y.passes Z hc hd K h S i u) - b‖ ≤ M*h^q ∧
        ‖(G.m z a).multiplier (ContinuousLinearMap.adjoint (Y.passes Z hc hd K h S i)
          (mirrorWave u)) - mirrorWave b‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ := screen_gated_packet G hz hc hd i hr hσ hB g m q
  refine ⟨U,M,hU,hM,d,hd',?_⟩
  filter_upwards [hm] with h he hh K z hzz hK a J hJ x ξ γ
  rcases he hh K z hzz hK a J hJ x ξ with hs|⟨h₁,h₂,c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg,β,hβ,hf⟩
  · exact Or.inl hs
  refine Or.inr ⟨h₁,h₂,c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg,β,hβ,?_⟩
  intro k
  obtain ⟨F,hF,hg'⟩ := hf k
  refine ⟨F,hF,hg',?_⟩
  rw [adjoint_gate_gap G]
  exact hg'

end Polygon.Transfer.NormalForm.Sectors.Mesh
