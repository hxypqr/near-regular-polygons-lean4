import Polygon.OrbitSpatialTerminalPair
import Polygon.OrbitSpatialExcessBound

/-! # From the propagated tests to angular separation and the excess-order estimate -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff Classical

def PropagationTest (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D)
    (x : space N) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4) :=
  ∀ (G : Coherent.Profile), ContDiff ℝ ∞ G.g → Function.support G.g = Metric.ball 0 1 →
  ∀ r : ℝ, 0 < r → ∀ b a : ℝ, 0 < b → b ≤ a → InBandPass C D b a →
  ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
    Y.TerminalPair S w ha Z hc hd (h • s • x) h (G.dilate hh) b a ρ
      (target (m+3)+1+2) M r i

theorem PropagationTest.pinned {ha : A.card = m+4} {hc : Away C}
    (h₅ : 5 ≤ N) {ℓ : ℝ} (hw : w ∈ Y.surviving ℓ Z S)
    (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hd : Surrounds D C)
    (H : Y.PropagationTest Z hc hd.away x S w ha) :
    Y.PinnedRapidTest Z hc hd.away x S w ha L := by
  intro G hf hg r hr
  obtain ⟨b,a,hb,ha',ht⟩ := inBandPass hd
  obtain ⟨ρ,M,hρ,hM,he⟩ := initial_pairs h₅ hw ha hs hnn hz hc hd.away hb ha' ht
    x G hf hg.subset (target (m+3)+1+2)
  obtain ⟨T,hT,hu⟩ := H G hf hg r hr b a hb ha' ht ρ hρ
  refine ⟨uniformCost (∑ i, M i) T a,uniformCost_nonneg a
    (Finset.sum_nonneg (fun i _ => hM i)) hT,?_⟩
  filter_upwards [he,hu] with h h₁ h₂ hh s hss
  exact pair_reduction hh hM hT (h₁ hh s hss) (h₂ hh s hss)

theorem excess_of_propagation (h₅ : 5 ≤ N) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Surrounds D C)
    {r η : ℝ} {σ : Accuracy P} {U : Y.Anchors}
    (H : ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
      ∀ A ⊆ Y.anchorCuts U S w, ∀ ha : A.card = m+4,
      (∀ i ∈ A, Y.Shielded Z S w i) → (∀ i ∈ A, i+1 ∉ A ∧ i-1 ∉ A) →
      Y.PropagationTest Z hc hd.away x S w ha) :
    Y.ExcessBounds (m+3) r Z σ η U C D x := by
  intro S w hw hw' A hA ha hs hnn
  have he := H S w hw hw' A hA ha hs hnn
  exact (he.pinned h₅ (Finset.mem_filter.mp hw).1 hs (fun j hj => (hnn j hj).1) hz hd).separation hz

end Polygon.Transfer.NormalForm.Sectors.Mesh
