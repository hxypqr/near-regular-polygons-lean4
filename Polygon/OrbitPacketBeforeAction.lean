import Polygon.OrbitPacketBeforeFamily

/-! Angular windows on small interior and wall charts of an actual ray. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent Coherent.Moving Shear.Billiard Shear.Billiard.Angular
open CutOrder ContinuousLinearMap Metric
open scoped SchwartzMap ContDiff Fin.CommRing ComplexConjugate
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
    {A : Finset (Fin (S.degree+1))}
    {z : space N} {K : Body} {U : Set 𝓢(Plane,ℂ)} {r b a : ℝ}

set_option maxHeartbeats 2100000 in
theorem Shielded.screen_actions (H : Y.Shielded Z S w i) (h₅ : 5 ≤ N)
    (F : Mobile Y Z) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (hb : 0 < b) (ha : b ≤ a) (ht : InBandPass C D b a)
    (X : space N) (hL : 0 ≤ L) (m : ℕ) (q : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    ∀ U : Set 𝓢(Plane,ℂ), Bornology.IsVonNBounded ℂ U → ∀ M : ℝ, 0 ≤ M →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∀ hF : F.Ready z,
      let Y' := F.place z hF
      let P₀ := Y'.passes Z hc hd K h S
      let D := Y'.gates S w i
      let W := angleScreen z (Y.A.edge (w i)) L (h^angleExponent m)
      ∀ (t : ℝ) (x ξ : Plane) (u : Ambient), b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*a →
      PassageOutput z K hh U ρ (h^angleExponent m) t (M*h^q) x ξ u →
      ‖(Y'.barriers S w (previous i) * P₀ i) (W.multiplier (D.multiplier u))‖ ≤ E*h^q := by
  obtain ⟨s,hs,hg⟩ := H.screen_family F hz hL m q
  refine ⟨s,hs,?_⟩
  intro ρ hρ hle U hU M hM
  obtain ⟨V,B,hV,hB,hv⟩ := hg ρ hρ hle U hU
  obtain ⟨E,hE,he⟩ := H.passage_actions h₅ F hz hc hd hb ha ht X m q hρ (le_refl (0:ℝ)) hV
  obtain ⟨R,hR',hcap⟩ := Y.steps_cap Z hc hd
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  refine ⟨R*M+(R*B+E),by positivity,?_⟩
  filter_upwards [he,hu,along_arc X hv,along_arc X (near_tables h₅ hR),
    along_arc X (normal_data hn hR)] with h he' hu' hv' hk hn'
  intro hh τ hτ z K hF Y' P₀ D W t x ξ u hlo hhi hout

  by_cases hx : (Y.A.supports (w (previous i)) ∩ interior K.pts).Nonempty
  case neg =>
    rw [mask_exchange W D,vacant_front (w:=w) (i:=i) F hF hc hd (hn' τ hτ) hh (W.multiplier u) hx,norm_zero]
    positivity
  obtain ⟨c,w',p,d,y,v,l,hc',hw,hl,hg',β,hβ,g,hgin,hclose⟩ := hout
  let v₀ := fun f => fold (room K) z l (Coherent.Moving.packet f hh y (‖ξ‖ • v))
  obtain ⟨f,hfin,happrox⟩ := hv' τ hτ hF (hn' τ hτ) (hk τ hτ) hx h ⟨hh,hu'⟩ hh
      y (‖ξ‖ • v) l hl g hgin
  have hpass : PassageOutput z K hh V ρ (h^angleExponent m) t (0*h^q) x ξ (v₀ f) := by
    refine ⟨c,w',p,d,y,v,l,hc',hw,hl,hg',1,norm_one,f,hfin,?_⟩
    rw [one_smul,zero_mul]
    exact (show ‖v₀ f - v₀ f‖ ≤ 0 by simp)
  let T := Y'.barriers S w (previous i) * P₀ i
  have hlast : ‖T (D.multiplier (v₀ f))‖ ≤ E*h^q :=
    by
      have hh₁ := (he' hh τ hτ hF t x ξ (v₀ f) hlo hhi hpass).1
      rw [CutOrder.front,←mul_assoc,mul_apply_eq_comp] at hh₁
      exact hh₁
  have hT : ‖T‖ ≤ R :=
    Sectors.Angular.clip_left (Y'.A.supportMask_norm _) (hcap (S.label i) K h)
  have hA : ‖T (W.multiplier (D.multiplier (v₀ g)))‖ ≤ (R*B+E)*h^q := by
    refine action_approx (h:=h) (q:=q) (M:=B) (β:=(1:ℂ)) (u:=W.multiplier (D.multiplier (v₀ g)))
      (v:=D.multiplier (v₀ f)) (A:=T) norm_one ?_ hT hlast
    rw [one_smul]
    exact happrox
  have hB' : ‖T * W.multiplier * D.multiplier‖ ≤ R :=
    Sectors.Angular.clip_right D.multiplier_bound
      (Sectors.Angular.clip_right W.multiplier_bound hT)
  have hT' : ‖(T * W.multiplier * D.multiplier) (v₀ g)‖ ≤ (R*B+E)*h^q := hA
  exact action_approx (h:=h) (q:=q) (M:=M) (T:=R*B+E) (A:=T * W.multiplier * D.multiplier)
    (v:=v₀ g) (u:=u) hβ hclose hB' hT'

end Polygon.Transfer.NormalForm.Sectors.Mesh
