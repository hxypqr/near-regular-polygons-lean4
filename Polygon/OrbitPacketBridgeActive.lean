import Polygon.OrbitPacketBridgeInterior
import Polygon.OrbitPacketBridgePassage

/-! # The exact alternative for the products tested against the frame

The first factor in each pair vanishes on every packet meeting the
boundary. The complementary factor can therefore be propagated from
the true frame vector whenever its estimate is needed. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution CutOrder Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped SchwartzMap ContDiff
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {A : Finset (Fin (S.degree+1))}

def ActivePassagePair (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (Z : Slab) (hc : Away C) (hd : Away D) (z : space N) {h : ℝ} (hh : 0 < h)
    (G : Coherent.Profile) (b a ρ : ℝ) (i : Fin (m+4)) (U : Set 𝓢(Plane,ℂ)) (E : ℝ) : Prop :=
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let F := Y.gates S w
  let K := body hn hR z
  let T := Y.passes Z hc hd K h S
  let W := Y.screensAt S w ha z h
  let γ := h^angleExponent (m+3)
  let t := passage ha (elapsed P S) i
  ∀ x ξ : Plane, Retained z K ρ γ t b a x ξ →
    let v := (G.dilate hh).scaled h x ξ
    let v' := (G.dilate hh).scaled h x (-ξ)
    let out := PassageOutput z K hh U ρ γ t E x ξ
    ((Y.barriers S w (previous j) * T j * reject (F j) (W i)) v' = 0 ∨
      out (mirrorWave (adjoint (CutOrder.follow ha (CutOrder.front F T) i).prod v'))) ∧
    (adjoint (reject (F (previous k)) (W (i+1)) * CutOrder.front F T k) v = 0 ∨
      out ((CutOrder.follow ha (back F T) i).prod v))

set_option maxHeartbeats 2000000 in
theorem active_passage_pair (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, j+1 ∉ A)
    (hw : ∀ j ∈ A, Y.Shielded Z S w j) (i : Fin (m+4))
    {ρ b a : ℝ} (hr : 0 < ρ) (hb : 0 < b)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (q : ℝ) :
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      ∀ hF : F.Ready z, (F.place z hF).ActivePassagePair S w ha Z hc hd z hh G b a ρ i U (M*h^q) := by
  obtain ⟨U,M,hU,hM,he⟩ := passage_scaled (B:=a) h₅ F X hz hc hd ha hs i hr hb G hf hg (m+3) q
  have he' := fun j => (hw _ (CutOrder.marked ha j)).interior_factors hz (m+3) hc hd
  have hL : 0 ≤ L := (passage_time (P:=P) ha hs i).1.le.trans
    (passage_time (P:=P) ha hs i).2.le
  refine ⟨U,M,hU,hM,?_⟩
  filter_upwards [he,arc_event X (eventually_all.mpr he'),along_arc X (near_tables h₅ hR),
    along_arc X (normal_data hn hR),along_arc X Y.fine.valid] with h hp hi ht hn' hv hh τ hτ z hF
  let K := body hn hR z
  have h₁ (j : Fin (m+4)) := hi τ hτ j hh (hn' τ hτ) (ht τ hτ) (hv τ hτ)
    (Y':=F.place z hF) w hF.double hF.valid (fun l => hF.support (w l)) hL
    (angleScreen_spec z (Y.A.edge (w (atSlot ha j))) L
      (show 0 < h^angleExponent (m+3) by positivity)) G hg
  obtain ⟨_,h₂⟩ := hp hh τ hτ
  intro x ξ hret
  by_cases hx : InteriorPacket K h x
  · obtain ⟨hback,hfront⟩ := h₂ x ξ hx hret w
    exact ⟨Or.inr hfront,Or.inr hback⟩
  exact ⟨Or.inl (h₁ i x (-ξ) hx).1,Or.inl (h₁ (i+1) x ξ hx).2⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
