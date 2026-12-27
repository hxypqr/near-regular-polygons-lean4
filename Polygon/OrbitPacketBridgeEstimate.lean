import Polygon.OrbitPacketBridgeBall
import Polygon.OrbitPacketBridgeMass

/-! # Initial packet alternatives for moving masks

The original support boxes supply both the single-endpoint symbol
and the geometric alternative. The tested operator, the barrier and
both masks are taken from the actual moving layout. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open CutOrder Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ComplexConjugate

variable {a b : ℝ}

set_option maxHeartbeats 2200000 in
theorem Shielded.mobile_estimates (H : Y.Shielded Z S w i) (V : Mobile Y Z)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m : ℕ)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (J : ℕ → ℝ)
    (hb : 0 < b) (ha : b ≤ a) (q : ℝ)
    (hc : Away C) (hd : Away D) (ht : InBandPass C D b a) :
    ∃ M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    let K := body hn hR z
    ∀ hh : 0 < h, Tail.Fan.NormalData K z → NearTable z K → Y.A.Valid K (displaced z) P.radius →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ {B : ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) J u →
    ∀ hV : V.Ready z,
    let Y' := V.place z hV
    let F := Y'.gates S w
    let P₀ := Y'.passes Z hc hd K h S
    (∀ {ρ t : ℝ},
    BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u (Y.A.supports (w i)) →
    ∀ x ξ : Plane,
    ‖(Y'.barriers S w (previous i) * P₀ i * reject (F i) u) ((G.dilate hh).scaled h x ξ)‖ ≤
      M*h^q*Coherent.weight ξ ∨ Retained z K ρ (h^angleExponent m) t b a x (-ξ)) ∧
    (∀ {ρ t : ℝ},
    BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u
      (Y.A.supports (w (previous i))) →
    ∀ x ξ : Plane,
    ‖adjoint (reject (F (previous i)) u * CutOrder.front F P₀ i) ((G.dilate hh).scaled h x ξ)‖ ≤
      T*h^q*Coherent.weight ξ ∨ Retained z K ρ (h^angleExponent m) t b a x ξ) := by
  obtain ⟨d,M,hM,he⟩ := H.mobile_initial_bound V m G.reverse (G.reverse_smooth hf)
    (by rwa [G.reverse_support]) J hb ha (q+1)
  obtain ⟨d',M',hM',he'⟩ := H.mobile_initial_bound V m G hf hg J hb ha (q+1)
  obtain ⟨T,hT,hs⟩ := H.single_symbol hb d
  obtain ⟨T',hT',hs'⟩ := H.single_symbol hb d'
  obtain ⟨B,hB,hp⟩ := pinned_bounds_of_supports Y Z hc hd
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  refine ⟨B*(M*T),B*(M'*T'),by positivity,by positivity,?_⟩
  filter_upwards [he,he',H.interior_factors hz m hc hd,(hs.and hs').prod_mk hu]
    with v h₁ h₂ hi hs₀
  rcases v with ⟨z,h⟩
  dsimp only at h₁ h₂ hi hs₀ ⊢
  intro hh hK hT₀ hA hx hy B₀ u hB₀ hU hV
  let Y' := V.place z hV
  have hi' := hi hh hK hT₀ hA (Y':=Y') w hV.double hV.valid
    (fun j => hV.support (w j)) hB₀ hU G hg
  have hp' := hp Y' hV.double (fun j => ⟨j,hV.support j⟩) hV.valid hK hh S w i (screen_real hU)
  constructor
  · intro ρ t hcases x ξ
    by_cases hxi : InteriorPacket (body hn hR z) h x
    case neg =>
      left
      rw [(hi' x ξ hxi).1,norm_zero]
      exact mul_nonneg (by positivity) (Coherent.weight_nonneg _)
    rcases h₁ hh hK hx hy hU (w i) (by simp) hcases x (-ξ) hxi with htest|hret
    case inr => exact Or.inr hret
    left
    have hn' : 0 ≤ M*T*h^(q+1)*Coherent.weight ξ :=
      mul_nonneg (by positivity) (Coherent.weight_nonneg _)
    rw [←cost_power hh]
    apply (hp' _ hn').1
    intro y hy' p hχ
    have hk := ht _ p hχ
    have hsym := hs₀.1.1 hK h p (elapsed P S i) hh hs₀.2 (hk.1.trans (le_abs_self _))
    have hsym' := hsym.2 y ⟨hV.support _ hy'.1,hy'.2⟩
    have he₁ := htest.direct hV.fine.smooth hU hk hT
      (f:=fun w' => wallKernel (Y.slotApertures Z S i) (Y.A.edge (w i)) z y w' h p (elapsed P S i))
      (fun x hx' => hsym' x ⟨hV.support _ hx'.1,hx'.2⟩)
    exact he₁
  intro ρ t hcases x ξ
  by_cases hxi : InteriorPacket (body hn hR z) h x
  case neg =>
    left
    rw [(hi' x ξ hxi).2,norm_zero]
    exact mul_nonneg (by positivity) (Coherent.weight_nonneg _)
  rcases h₂ hh hK hx hy hU (w (previous i)) (by simp) hcases x ξ hxi with htest|hret
  case inr => exact Or.inr hret
  left
  have hn' : 0 ≤ M'*T'*h^(q+1)*Coherent.weight ξ :=
    mul_nonneg (by positivity) (Coherent.weight_nonneg _)
  rw [←cost_power hh]
  apply (hp' _ hn').2
  intro y hy' p hχ
  have hk := ht _ p hχ
  have hsym := hs₀.1.2 hK h p (elapsed P S i) hh hs₀.2 (hk.1.trans (le_abs_self _))
  have hsym' := hsym.1 y ⟨hV.support _ hy'.1,hy'.2⟩
  exact htest.adjoint hk hT'
    (f:=fun w' => wallKernel (Y.slotApertures Z S i) (Y.A.edge (w i)) z w' y h p (elapsed P S i))
    (fun x hx' => hsym' x ⟨hV.support _ hx'.1,hx'.2⟩)

end Polygon.Transfer.NormalForm.Sectors.Mesh
