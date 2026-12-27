import Polygon.OrbitSpatialAngularMarked
import Polygon.OrbitRouteFollowBound
import Polygon.OrbitSpatialSlotTruncation

/-! # Unmatched angles need only be estimated at neighboring marked visits -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

def NeighborTest (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (Ω : Fin (S.degree+1) → space N → ℝ → FilterMask → Prop) :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
    let p := h • t • x
    let X := Y.restrictedOp Z C D p h S w
    ∃ U V : Fin (m+4) → FilterMask,
      (∀ i, Ω (atSlot ha i) p h (U i) ∧ Ω (atSlot ha i) p h (V i)) ∧
      Angular.Adjacent (fun i => X (atSlot ha i)) (fun i => (follow ha X i).prod)
        (fun i => (U i).multiplier) (fun i => (V i).multiplier)
        (E*h^(target (m+3)+1))

lemma mask_contracts (u : FilterMask) : ‖u.multiplier‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one u.clip_le

theorem NeighborTest.truncate (ha : A.card = m+4)
    {Ω : Fin (S.degree+1) → space N → ℝ → FilterMask → Prop}
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (H : Y.NeighborTest Z C D x S w ha Ω)
    (hg : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ i ∈ A,
      let p := h • t • x
      let X := Y.restrictedOp Z C D p h S w i
      ‖X‖ ≤ B ∧ Square X (B/h) ∧
        ∀ u v : FilterMask, Ω i p h u → Ω i p h v →
          ‖u.multiplier * X * v.multiplier‖ ≤ B*h^angleExponent (m+3) ∧
          Square (u.multiplier * X * v.multiplier) (B*h^(2*angleExponent (m+3)-1))) :
    Y.SlotTruncation (m+3) Z C D x S w := by
  obtain ⟨M,_,hM⟩ := follow_moving hz hc hd
  obtain ⟨B,hb,hB⟩ := hg
  obtain ⟨E,_,hE⟩ := H
  let K := max B (max M E)
  have h₁ : B ≤ K := le_max_left _ _
  have h₂ : M ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : E ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have h₀ := hb.trans h₁
  refine ⟨K^3,by positivity,?_⟩
  filter_upwards [hB,hE,along_arc x hM,self_mem_nhdsWithin] with h hbh heh hmh hh t ht
  change 0 < h at hh
  obtain ⟨U,V,hu,he⟩ := heh t ht
  refine Angular.marked ha _ (fun i => (U i).multiplier) (fun i => (V i).multiplier)
    hh h₀ (fun i => (hmh t ht h hh S w ha i).trans h₂)
    (fun _ => mask_contracts _) (fun _ => mask_contracts _) ?_ ?_ ?_
  · intro i
    obtain ⟨hn,hs,_⟩ := hbh t ht _ (CutOrder.marked ha i)
    exact ⟨hn.trans h₁,Angular.enlarge hs (div_le_div_of_nonneg_right h₁ hh.le)⟩
  · intro i
    obtain ⟨hn,hs⟩ := (hbh t ht _ (CutOrder.marked ha i)).2.2 _ _ (hu i).1 (hu i).2
    exact ⟨hn.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),
      Angular.enlarge hs (mul_le_mul_of_nonneg_right h₁ (by positivity))⟩
  intro i
  have hl := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ h^(target (m+3)+1))
  exact ⟨(he i).1.trans hl,(he i).2.trans hl⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

