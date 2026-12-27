import Polygon.OrbitSpatialWaveTrialPair

/-! # From stepwise trial waves to the excess-visit rate -/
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
open scoped ContDiff

def TrialTest (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D)
    (x : space N) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4) :=
  ∀ (G : Coherent.Profile), ContDiff ℝ ∞ G.g → Function.support G.g = Metric.ball 0 1 →
  ∀ r : ℝ, 0 < r → ∀ b a : ℝ, 0 < b → b ≤ a → InBandPass C D b a →
  ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
    Y.TrialPair S w ha Z hc hd (h • s • x) h (G.dilate hh) b a ρ
      (target (m+3)+1+2) M r i

theorem TrialTest.propagation {ha : A.card = m+4} {hc : Away C} {hd : Away D}
    (H : Y.TrialTest Z hc hd x S w ha) : Y.PropagationTest Z hc hd x S w ha := by
  intro G hf hg r hr b a hb ha' ht ρ hρ
  obtain ⟨B,hB,hb'⟩ := Y.steps_cap Z hc hd
  obtain ⟨M,hM,he⟩ := H G hf hg r hr b a hb ha' ht ρ hρ
  have hn : 0 ≤ B := zero_le_one.trans hB
  refine ⟨(B+1)^(P.n+1)*M,by positivity,?_⟩
  filter_upwards [he] with h hh hp t ht' i
  exact (hh hp t ht' i).terminal hp hM hn (fun l => hb' (S.label l) _ h)

theorem excess_of_trials (h₅ : 5 ≤ N) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Surrounds D C)
    {r η : ℝ} {σ : Accuracy P} {U : Y.Anchors}
    (H : ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
      ∀ A ⊆ Y.anchorCuts U S w, ∀ ha : A.card = m+4,
      (∀ i ∈ A, Y.Shielded Z S w i) → (∀ i ∈ A, i+1 ∉ A ∧ i-1 ∉ A) →
      Y.TrialTest Z hc hd.away x S w ha) :
    Y.ExcessBounds (m+3) r Z σ η U C D x := by
  refine excess_of_propagation h₅ hz hc hd ?_
  intro S w hw hw' A hA ha hs hnn
  exact (H S w hw hw' A hA ha hs hnn).propagation

end Polygon.Transfer.NormalForm.Sectors.Mesh
