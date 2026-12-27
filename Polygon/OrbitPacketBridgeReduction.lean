import Polygon.OrbitPacketBridgeActive

/-! # Reduction of the two rapid estimates to local terminal actions

The output tested at the far end is still in the range of its final
spatial gate. This retains the support information needed for the
strict kernel. The intermediate propagation has been removed from
both terminal tests. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution CutOrder Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped SchwartzMap ContDiff Fin.CommRing
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {A : Finset (Fin (S.degree+1))}

def FoldedTerminalPair (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (Z : Slab) (hc : Away C) (hd : Away D) (z : space N) {h : ℝ} (hh : 0 < h)
    (b a ρ : ℝ) (i : Fin (m+4)) (U : Set 𝓢(Plane,ℂ)) (E B : ℝ) : Prop :=
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let F := Y.gates S w
  let K := body hn hR z
  let T := Y.passes Z hc hd K h S
  let W := Y.screensAt S w ha z h
  let γ := h^angleExponent (m+3)
  let t := passage ha (elapsed P S) i
  ∀ x ξ : Plane, b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*a →
    let out := PassageOutput z K hh U ρ γ t E x ξ
    (∀ u : Ambient, (∃ v, u = adjoint (F (previous k)).multiplier v) →
      out (mirrorWave u) → ‖adjoint (CutOrder.front F T k) u‖ ≤ B) ∧
    (∀ u : Ambient, (∃ v, u = (F j).multiplier v) →
      out u → ‖(Y.barriers S w (previous j) * T j * (W i).multiplier) u‖ ≤ B)

set_option maxHeartbeats 1200000 in
private lemma front_ends {n k : ℕ} [NeZero k] {s : Finset (Fin (n+1))}
    (ha : s.card = k) (hs : ∀ j ∈ s, j+1 ∉ s) (i : Fin k)
    (F : Fin (n+1) → FilterMask) (T : Fin (n+1) → Sectors.Angular.Op) (u : Ambient) :
    ∃ v, adjoint (CutOrder.follow ha (CutOrder.front F T) i).prod u =
      adjoint (F (previous (atSlot ha (i+1)))).multiplier v := by
  have hp (j : Fin (n+1)) : j-1 = previous j := by
    rw [sub_eq_iff_eq_add,previous_step]
  rw [follow_last ha _ hs,List.prod_append,List.prod_singleton,hp (atSlot ha (i+1)),return_mul]
  unfold CutOrder.front
  rw [return_mul]
  exact ⟨_,rfl⟩

private lemma back_ends {n k : ℕ} [NeZero k] {s : Finset (Fin (n+1))}
    (ha : s.card = k) (hs : ∀ j ∈ s, j+1 ∉ s) (i : Fin k)
    (F : Fin (n+1) → FilterMask) (T : Fin (n+1) → Sectors.Angular.Op) (u : Ambient) :
    ∃ v, (CutOrder.follow ha (back F T) i).prod u = (F (atSlot ha i)).multiplier v := by
  rw [follow_first ha _ hs,List.prod_cons,back,previous_next]
  exact ⟨_,rfl⟩

variable {ha : A.card = m+4} {hc : Away C} {hd : Away D} {h b a ρ q : ℝ}
    {z : space N} {G : Coherent.Profile}

set_option maxHeartbeats 1500000 in
theorem folded_pair_reduction {M T E : Fin (m+4) → ℝ}
    {U : Fin (m+4) → Set 𝓢(Plane,ℂ)} (hh : 0 < h)
    (hs : ∀ j ∈ A, j+1 ∉ A)
    (hm : ∀ i, 0 ≤ M i) (ht : ∀ i, 0 ≤ T i)
    (hi : ∀ i, Y.InitialPair S w ha Z hc hd z h (G.dilate hh) b a ρ (q+2) (M i) i)
    (hp : ∀ i, Y.ActivePassagePair S w ha Z hc hd z hh G b a ρ i (U i) (E i))
    (he : ∀ i, Y.FoldedTerminalPair S w ha Z hc hd z hh b a ρ i (U i) (E i) (T i*h^(q+2)))
    (r : ℝ) :
    Y.PinnedRapidSides S w ha (Y.passes Z hc hd (body hn hR z) h S) (Y.screensAt S w ha z h)
      (G.dilate hh) h q (uniformCost (∑ i, M i) (∑ i, T i) a) r := by
  intro i
  have hm' := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hm j)
  have ht' := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => ht j)
  have hM : M i ≤ ∑ i, M i := Finset.single_le_sum (f:=M) (fun j _ => hm j) (Finset.mem_univ i)
  have hT : T i ≤ ∑ i, T i := Finset.single_le_sum (f:=T) (fun j _ => ht j) (Finset.mem_univ i)
  have hl (ξ : Plane) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM (show 0 ≤ h^(q+2) by positivity)) (Coherent.weight_nonneg ξ)
  have ht'' := mul_le_mul_of_nonneg_right hT (show 0 ≤ h^(q+2) by positivity)
  have hzero (ξ : Plane) : 0 ≤ uniformCost (∑ i, M i) (∑ i, T i) a * h^(q+2) * Coherent.weight ξ :=
    mul_nonneg (mul_nonneg (uniformCost_nonneg a hm' ht') (by positivity)) (Coherent.weight_nonneg _)
  obtain ⟨h₁,h₂⟩ := hi i
  constructor
  · intro x ξ _
    rcases h₁ x ξ with hfast|hret
    · exact Or.inl (absorb_fast hh ht' (hfast.trans (hl ξ)))
    have hb := (hp i x (-ξ) hret).1
    rw [neg_neg] at hb
    rcases hb with hz|hout
    · exact Or.inl (by rw [hz,norm_zero]; exact hzero ξ)
    have hlast := (he i x (-ξ) hret.1 hret.2.1).1 _ (front_ends ha hs i _ _ _) hout
    right
    rw [return_mul]
    exact absorb_annulus hh hm' ht' (by simpa using hret.2.1) (hlast.trans ht'')
  intro x ξ _
  rcases h₂ x ξ with hfast|hret
  · exact Or.inr (absorb_fast hh ht' (hfast.trans (hl ξ)))
  rcases (hp i x ξ hret).2 with hz|hout
  · exact Or.inr (by rw [hz,norm_zero]; exact hzero ξ)
  have hlast := (he i x ξ hret.1 hret.2.1).2 _ (back_ends ha hs i _ _ _) hout
  exact Or.inl (absorb_annulus hh hm' ht' hret.2.1 (hlast.trans ht''))

end Polygon.Transfer.NormalForm.Sectors.Mesh
