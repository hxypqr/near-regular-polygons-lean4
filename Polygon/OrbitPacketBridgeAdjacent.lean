import Polygon.OrbitPacketBridgeMobile

/-! # Adjacent marked visits in the moving operator product -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Coherent Shear.Billiard Shear.Billiard.Angular CutOrder
variable {m : ℕ} {a b : ℝ} {A : Finset (Fin (S.degree+1))}

set_option maxHeartbeats 1800000 in
theorem mobile_adjacent (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (q : ℝ) (he : FoldedTests F S w ha hc hd x b a (q+2)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let z := h • s • x
      ∀ hF : F.Ready z,
      let X := (F.place z hF).restrictedOp Z C D z h S w
      let U := Y.screensAt S w ha z h
      Sectors.Angular.Adjacent (fun i => X (atSlot ha i)) (fun i => (follow ha X i).prod)
        (fun i => (U i).multiplier) (fun i => (U i).multiplier) (E*h^q) := by
  obtain ⟨G,hf,hg⟩ := small_profile (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨r,hr,hr'⟩ := enclosed Y.fine.smooth
  obtain ⟨M,hM,hm⟩ :=
    mobile_pinned_reduction h₅ F hw ha hs hnn hz hc hd hb ha' ht x q he G hf hg.subset
  obtain ⟨B,hB,hb'⟩ := Y.steps_cap Z hc hd
  let T := 2*B^(P.n+1)*B^(P.n+1)
  have hT : 0 ≤ T := by unfold T; positivity
  have hp := cost_nonneg (r+1) (mul_nonneg hT hM)
  refine ⟨(2*π)⁻¹^2 * packetCost (r+1) (T*M),by positivity,?_⟩
  filter_upwards [hm,along_arc x (normal_data hn hR),self_mem_nhdsWithin,
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h h₁ hn' hh hu s hs' z hF
  change 0 < h at hh
  let Y' := F.place z hF
  have hW (i) := angleScreen_spec z (Y.A.edge (w (atSlot ha i))) L
    (show 0 < h^angleExponent (m+3) by positivity)
  have hE : Enclosed Y'.A r := fun j _ hy => hr' j _ (hF.support j hy)
  have hcap : PacketCaps (Y'.gates S w) (Y'.passes Z hc hd (body hn hR z) h S) T :=
    packet_caps _ (slot_count (P:=P) S) hB (fun i => hb' (S.label i) _ h)
  exact PinnedRapidSides.adjacent hg.subset hh hu hE
    (e:=fun i => Y.A.edge (w (atSlot ha i))) hW hcap
    (restricted_front (Y:=Y') hF.valid (hn' s hs') hF.double hc hd hh w)
    (h₁ hh s hs' hF (r+1))

end Polygon.Transfer.NormalForm.Sectors.Mesh
