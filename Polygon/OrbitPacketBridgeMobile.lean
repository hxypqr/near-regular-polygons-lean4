import Polygon.OrbitPacketBridgeEstimate
import Polygon.OrbitPacketBridgeReduction

/-! # From the actual moving coherent frame to local folded tests

All interior localization, nonstationary initial bounds and passage
propagation estimates are discharged here. The remaining tests each
involve a single marked physical propagator. -/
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
open scoped SchwartzMap
variable {m : ℕ} {a b : ℝ} {A : Finset (Fin (S.degree+1))}

set_option maxHeartbeats 1600000 in
theorem mobile_initial_pairs (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (q : ℝ) :
    ∃ (ρ : ℝ) (M : Fin (m+4) → ℝ), 0 < ρ ∧ (∀ i, 0 ≤ M i) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
      let z := h • s • x
      ∀ hF : F.Ready z, (F.place z hF).InitialPair S w ha Z hc hd z h
        (G.dilate hh) b a ρ q (M i) i := by
  obtain ⟨ρ,hr,he⟩ := lifted_gaps h₅ hw ha hs hnn x (m+3)
  obtain ⟨X,hX⟩ := Y.realizes hw
  have hne (j) : (Y.A.supports (w j)).Nonempty := ⟨_,hX j⟩
  let J := Annulus.jetCost (charts N L).ncard
  choose M T hM hT h₁ using fun i => (hs _ (CutOrder.marked ha i)).mobile_estimates F hz (m+3)
    G hf hg J hb ha' q hc hd ht
  refine ⟨ρ,fun i => M i + T (i+1),hr,fun i => add_nonneg (hM i) (hT _),?_⟩
  filter_upwards [he,arc_event x (eventually_all.mpr h₁),
    along_arc x (normal_data hn hR),along_arc x (near_tables h₅ hR),along_arc x Y.fine.valid]
    with h hg' hu hn' ht' hy hh s hss i z hF
  have hU (j : Fin (m+4)) := angleScreen_spec z
    (Y.A.edge (w (atSlot ha j))) L (show 0 < h^angleExponent (m+3) by positivity)
  obtain ⟨hL,hj,hk⟩ := hg' s hss i
  have hl := hL.1.le.trans hL.2.le
  have hv (j) := hu s hss j hh (hn' s hss) (ht' s hss) (hy s hss)
    (hne _) (hne _) hl (hU j) hF
  constructor
  · intro p ξ
    refine ((hv i).1 hj p ξ).imp_left (fun h₃ => h₃.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (hT _)) (by positivity)) (Coherent.weight_nonneg _)
  intro p ξ
  refine ((hv (i+1)).2 hk p ξ).imp_left (fun h₃ => h₃.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (hM _)) (by positivity)) (Coherent.weight_nonneg _)

/-- The two local terminal actions at consecutive cuts, uniformly for
a bounded family of envelopes. No propagation operators for the
intervening unmarked word occur in this condition. -/
def FoldedTests (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (hc : Away C) (hd : Away D) (x : space N) (b a q : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ i : Fin (m+4),
  ∀ U : Set 𝓢(Plane,ℂ), Bornology.IsVonNBounded ℂ U →
  ∀ M : ℝ, 0 ≤ M → ∃ T : ℝ, 0 ≤ T ∧
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1,
    let z := h • s • x
    ∀ hF : F.Ready z, (F.place z hF).FoldedTerminalPair S w ha Z hc hd z hh b a ρ i U
      (M*h^q) (T*h^q)

set_option maxHeartbeats 1800000 in
theorem mobile_pinned_reduction (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (q : ℝ) (he : FoldedTests F S w ha hc hd x b a (q+2))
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
  choose U B hU hB hp using fun i =>
    active_passage_pair (a:=a) h₅ F x hz hc hd ha hnn hs i hρ hb G hf hg (q+2)
  choose T hT ht' using fun i => he ρ hρ i (U i) (hU i) (B i) (hB i)
  refine ⟨uniformCost (∑ i, M i) (∑ i, T i) a,uniformCost_nonneg a
    (Finset.sum_nonneg (fun i _ => hM i)) (Finset.sum_nonneg (fun i _ => hT i)),?_⟩
  filter_upwards [hi,eventually_all.mpr hp,eventually_all.mpr ht'] with h h₁ h₂ h₃ hh s hss z hF r
  exact folded_pair_reduction (Y:=F.place z hF) (G:=G) (U:=U)
    (E:=fun i => B i*h^(q+2)) hh hnn hM hT (fun i => h₁ hh s hss i hF)
    (fun i => h₂ i hh s hss hF) (fun i => h₃ i hh s hss hF) r

end Polygon.Transfer.NormalForm.Sectors.Mesh
