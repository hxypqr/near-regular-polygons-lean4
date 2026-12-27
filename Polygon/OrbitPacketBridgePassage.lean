import Polygon.OrbitPacketBridge

/-! # Propagation of the true coherent frame on a moving mesh

The two passages use the same frame profile, even for complex windows.
The adjoint passage reverses momentum. All charts and the terminal
phase estimates refer to the physical ray. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent Coherent.Moving Shear.Billiard Shear.Billiard.Angular
open CutOrder
open scoped SchwartzMap ComplexConjugate ContDiff

variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}
    {k : ℕ} [NeZero k] {A : Finset (Fin (S.degree+1))}

/-- An approximation by a folded packet at an endpoint whose radial
phases, including the reflected ones, obey the terminal derivative bound. -/
def PassageOutput (z : space N) (K : Body) {h : ℝ} (hh : 0 < h)
    (U : Set 𝓢(Plane,ℂ)) (r γ T E : ℝ) (x ξ : Plane) (u : Ambient) : Prop :=
  let ρ := min (r/2) 1 * γ / 64
  ∃ (c w : List (Fin N)) (p v y e : Plane) (l : Option (Fin N)),
    Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧ diskChart z K y ρ l ∧
    (∀ a : List (Fin N), a.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ (r/2)*γ/32 →
      ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
      ‖ξ‖*γ/32 <
        ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z a (point j z)) η) z'‖) ∧
    ∃ β : ℂ, ‖β‖ = 1 ∧ ∃ f ∈ U,
      ‖u - β • fold (room K) z l (Moving.packet f hh y (‖ξ‖ • e))‖ ≤ E

set_option maxHeartbeats 1800000 in
theorem passage_scaled (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (ha : A.card = k) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k)
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (m : ℕ) (q : ℝ) :
    let T := passage ha (elapsed P S) i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∃ hF : F.Ready z,
      ∀ x ξ : Plane, InteriorPacket K h x → Retained z K r (h^angleExponent m) T σ B x ξ →
      ∀ a : (F.place z hF).SlotWord S,
      let mask := (F.place z hF).gates S a
      let P₀ := (F.place z hF).passes Z hc hd K h S
      let out := PassageOutput z K hh U r (h^angleExponent m) T (M*h^q) x ξ
      out ((CutOrder.follow ha (back mask P₀) i).prod ((G.dilate hh).scaled h x ξ)) ∧
      out (mirrorWave (ContinuousLinearMap.adjoint
        (CutOrder.follow ha (CutOrder.front mask P₀) i).prod ((G.dilate hh).scaled h x (-ξ)))) := by
  intro T
  have hg' : Function.support G.reverse.g ⊆ Metric.ball 0 1 := by
    rwa [G.reverse_support]
  let g := G.reverse.asSchwartz (G.reverse_smooth hf) hg'
  let g' := G.asSchwartz hf hg
  let V : Set 𝓢(Plane,ℂ) := {g} ∪ {g'}
  have hV : Bornology.IsVonNBounded ℂ V :=
    (Bornology.isVonNBounded_singleton g).union (Bornology.isVonNBounded_singleton g')
  obtain ⟨U,M,hU,hM,he⟩ :=
    passage_packets (B:=B) h₅ F X hz hc hd ha hs i hr hσ hV m q
  refine ⟨U,M,hU,hM,?_⟩
  filter_upwards [he,along_arc X (near_tables h₅ hR)] with h hv ht hh τ hτ z K
  obtain ⟨hF,h₁⟩ := hv hh g (Or.inl rfl) τ hτ
  obtain ⟨_,h₂⟩ := hv hh g' (Or.inr rfl) τ hτ
  refine ⟨hF,?_⟩
  intro x ξ hx hret a mask P₀ out
  have hK : Arena z K := (ht τ hτ).toArena
  have hr' : 0 < min (r/2) 1 * h^angleExponent m / 64 := by positivity
  constructor
  · obtain ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,ht',ha'⟩ := h₁ x ξ hret
    refine ⟨c,w,p,v,y,e,l,hL,hw,hl,ht',?_⟩
    have h₃ := (ha' a).1
    rw [packet_scaled g hh x ξ G (fun _ => rfl),G.view_scaled hg hh hK hx hL hr' hj] at h₃
    exact h₃
  obtain ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,ht',ha'⟩ := h₂ x ξ hret
  obtain ⟨β,hβ,f,hf',he'⟩ := (ha' a).2
  refine ⟨c,w,p,v,y,e,l,hL,hw,hl,ht',β,hβ,f,hf',?_⟩
  have hg'' (u : Plane) : g' u = conj (G.reverse.g u) :=
    (starRingEnd_self_apply (G.g u)).symm
  rw [packet_scaled g' hh x ξ G.reverse hg'',G.reverse.view_scaled hg' hh hK hx hL hr' hj,
    G.mirror_scaled] at he'
  rw [← mirror_norm,mirror_sub,mirror_twice]
  exact he'

end Polygon.Transfer.NormalForm.Sectors.Mesh
