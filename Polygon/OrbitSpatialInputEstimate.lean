import Polygon.OrbitSpatialPacketBand

/-! # Rapid decay or transport for the input factor -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ContDiff
variable {i : Fin (S.degree+1)} {b a : ℝ}

set_option maxHeartbeats 750000 in
theorem Shielded.input_estimate (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m : ℕ)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (J : ℕ → ℝ) (hb : 0 < b) (ha : b ≤ a) (q : ℝ)
    (hc : Away C) (hd : Away D) (ht : InBandPass C D b a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ hh : 0 < h, ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    ∀ {B : ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) J u →
    ∀ {ρ t : ℝ},
    BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u (Y.A.supports (w i)) →
    ∀ c ξ : Plane,
    let F := Y.gates S w
    let T := Y.passes Z hc hd K h S
    ‖(Y.barriers S w (previous i) * T i * reject (F i) u) ((G.dilate hh).scaled h c ξ)‖ ≤
      M*h^q*Coherent.weight ξ ∨
    Retained z K ρ (h^angleExponent m) t b a c (-ξ) := by
  obtain ⟨B,hB,hb'⟩ := Y.pinned_bounds Z hz hc hd
  obtain ⟨M,hM,he⟩ := H.input_scalar hz m G hf hg J hb ha (q+1)
  refine ⟨B*M,mul_nonneg hB hM,?_⟩
  filter_upwards [he] with v hv
  rcases v with ⟨z,h⟩
  dsimp only at hv ⊢
  intro hh K Hn Hv Ha B' u hB' Hs ρ t Hc c ξ
  rcases hv hh Hn Hv Ha hB' Hs Hc c ξ with h₁|h₂
  · left
    have hn : 0 ≤ M*h^(q+1)*Coherent.weight ξ :=
      mul_nonneg (by positivity) (Coherent.weight_nonneg _)
    rw [←cost_power hh]
    exact (hb' Ha Hn hh S w i (screen_real Hs) _ hn).1
      (fun x hx p hp => h₁ x hx p (ht _ p hp))
  exact Or.inr ⟨by simpa using h₂.1,by simpa using h₂.2.1,h₂.2.2⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
