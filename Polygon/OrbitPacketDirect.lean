import Polygon.OrbitPacketBefore
import Polygon.OrbitPacketBridgeRate

/-! # Direct decay of the two packet products

Only the backward pass through the angular screen is needed as input.
The forward estimate acts on the original interior packet. -/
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
open Evolution
variable {m : ℕ} {a b : ℝ} {A : Finset (Fin (S.degree+1))}

/-- Backward physical propagation with the screen at the marked cut. -/
def BackTest (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (hc : Away C) (hd : Away D) (X : space N) (b a q : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ i : Fin (m+4), ∀ G : Coherent.Profile,
    ContDiff ℝ ∞ G.g → Function.support G.g ⊆ Metric.ball 0 1 →
    let T := passage ha (elapsed P S) i
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∀ hF : F.Ready z, ∀ x ξ : Plane, InteriorPacket K h x →
      Retained z K r (h^angleExponent (m+3)) T b a x ξ →
      let mask := (F.place z hF).gates S w
      let P₀ := (F.place z hF).passes Z hc hd K h S
      ‖((F.place z hF).barriers S w (previous (atSlot ha i)) * P₀ (atSlot ha i) *
          ((F.place z hF).screensAt S w ha z h i).multiplier *
          (CutOrder.follow ha (back mask P₀) i).prod) ((G.dilate hh).scaled h x ξ)‖ ≤ E*h^q

set_option maxHeartbeats 3000000 in
theorem back_pinned_reduction (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (q : ℝ) (he : BackTest F S w ha hc hd x b a (q+2))
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1,
      let z := h • s • x
      ∀ hF : F.Ready z, ∀ r : ℝ,
      let Y' := F.place z hF
      Y'.PinnedRapidSides S w ha (Y'.passes Z hc hd (body hn hR z) h S)
        (Y'.screensAt S w ha z h) (G.dilate hh) h q M r := by
  obtain ⟨ρ,M,hρ,hM,hi⟩ :=
    mobile_initial_pairs h₅ F hw ha hs hnn hz hc hd hb ha' ht x G hf hg (q+2)
  choose U hU hu using fun i : Fin (m+4) =>
    actual_front_decay h₅ F x hz hc hd ha hnn i (hs _ (CutOrder.marked ha (i+1)))
      hρ hb ha' ht G hf hg (m+3) (q+2)
  choose V hV hv using fun i => he ρ hρ i G hf hg
  let T := fun i => U i + V i
  have hT (i) : 0 ≤ T i := add_nonneg (hU i) (hV i)
  have he' := fun j => (hs _ (CutOrder.marked ha j)).interior_factors hz (m+3) hc hd
  have hL : 0 ≤ L := (passage_time (P:=P) ha hnn 0).1.le.trans
    (passage_time (P:=P) ha hnn 0).2.le
  have hm' := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hM j)
  have ht' := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hT j)
  refine ⟨uniformCost (∑ i, M i) (∑ i, T i) a,uniformCost_nonneg a hm' ht',?_⟩
  filter_upwards [hi,eventually_all.mpr hu,eventually_all.mpr hv,
    arc_event x (eventually_all.mpr he'),along_arc x (near_tables h₅ hR),
    along_arc x (normal_data hn hR),along_arc x Y.fine.valid]
    with h h₀ hfront hback hint ht₀ hn' hy hh s hss z hF r
  have h₃ (j : Fin (m+4)) := hint s hss j hh (hn' s hss) (ht₀ s hss) (hy s hss)
    (Y':=F.place z hF) w hF.double hF.valid (fun l => hF.support (w l)) hL
    (angleScreen_spec z (Y.A.edge (w (atSlot ha j))) L
      (show 0 < h^angleExponent (m+3) by positivity)) G hg
  intro Y' i
  have hm : M i ≤ ∑ i, M i := Finset.single_le_sum (f:=M) (fun j _ => hM j) (Finset.mem_univ i)
  have ht : T i ≤ ∑ i, T i := Finset.single_le_sum (f:=T) (fun j _ => hT j) (Finset.mem_univ i)
  have hl (ξ : Plane) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (show 0 ≤ h^(q+2) by positivity)) (Coherent.weight_nonneg ξ)
  have ht₁ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hV i)).trans ht)
    (show 0 ≤ h^(q+2) by positivity)
  have ht₂ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (hU i)).trans ht)
    (show 0 ≤ h^(q+2) by positivity)
  have hzero (ξ : Plane) : 0 ≤ uniformCost (∑ i, M i) (∑ i, T i) a * h^(q+2) * Coherent.weight ξ :=
    mul_nonneg (mul_nonneg (uniformCost_nonneg a hm' ht') (by positivity)) (Coherent.weight_nonneg _)
  obtain ⟨h₁,h₂⟩ := h₀ hh s hss i hF
  constructor
  · intro p ξ _
    rcases h₁ p ξ with hfast|hret
    · exact Or.inl (absorb_fast hh ht' (hfast.trans (hl ξ)))
    by_cases hp : InteriorPacket (body hn hR z) h p
    · have hlast := hfront i hh s hss hF p (-ξ) hp hret
      rw [neg_neg] at hlast
      exact Or.inr (absorb_annulus hh hm' ht' (by simpa using hret.2.1) (hlast.trans ht₁))
    exact Or.inl ((norm_eq_zero.mpr (h₃ i p ξ hp).1).trans_le (hzero ξ))
  intro p ξ _
  rcases h₂ p ξ with hfast|hret
  · exact Or.inr (absorb_fast hh ht' (hfast.trans (hl ξ)))
  by_cases hp : InteriorPacket (body hn hR z) h p
  · have hlast := hback i hh s hss hF p ξ hp hret
    exact Or.inl (absorb_annulus hh hm' ht' hret.2.1 (hlast.trans ht₂))
  exact Or.inr ((norm_eq_zero.mpr (h₃ (i+1) p ξ hp).2).trans_le (hzero ξ))

end Polygon.Transfer.NormalForm.Sectors.Mesh
