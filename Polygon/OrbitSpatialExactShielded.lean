import Polygon.OrbitSpatialExactComparison

/-! # Truncation using only the strictness of the active cuts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}


variable {m j : ℕ} {U : Y.Anchors}
    {r η q : ℝ} {σ : Accuracy P} {k : ℕ}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

theorem leading_truncation_of_shielded (h₅ : 5 ≤ N) (hv : ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
      (Y.anchorCuts U S w).card = m → ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i)
    (hw : w ∈ Y.tipSlots r Z σ η S) (H : Surrounds D C) (x : space N) (hk : q ≤ k) :
    Rate q (fun h s => Y.leadingValue m U Z C D x S w h s -
      Y.truncatedLeading m U Z C D x S w k h s) := by
  by_cases hc : (Y.anchorCuts U S w).card = m
  · let X := U S w
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
    by_cases ha : Y.ActiveSlot U S w
    · have hs := hv S w hw ha hc
      have ht : ∀ i, i ∉ J → Y.Shielded Z S w i :=
        fun i hi => hs i (Finset.mem_compl.mpr hi)
      have he (l : Fin (S.degree+1) → Beam.Image) (_ : l ∈ Y.stationarySheets S w X) :=
        Y.truncated_rate Z S w X J (seriesBundle ht) l h₅ H x hk
      simpa only [leadingValue,truncatedLeading,stationarySum,if_pos hc,dif_pos ht,
        Finset.sum_sub_distrib,J,X] using Rate.sum _ _ he
    have hz := Finset.not_nonempty_iff_eq_empty.mp ha
    refine ⟨0,Eventually.of_forall fun h s _ => ?_⟩
    simp [leadingValue,truncatedLeading,stationarySum,hc,hz]
  exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [leadingValue,truncatedLeading,hc]⟩

theorem trace_truncation_of_shielded (h₅ : 5 ≤ N) (hv : ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
      (Y.anchorCuts U S w).card = m → ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i)
    (H : Surrounds D C) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (x : space N) (hk : q ≤ k) :
    Rate q (fun h s => Y.leadingTrace m r F Z σ η U C D x h s -
      Y.truncatedTrace m r F Z σ η U C D x k h s) := by
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.leadingValue m U Z C D x (F E) w h s
  let g E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.truncatedLeading m U Z C D x (F E) w k h s
  refine signed_rate f g fun E => ?_
  have he (w : Y.SlotWord (F E)) (hw : w ∈ Y.tipSlots r Z σ η (F E)) :=
    leading_truncation_of_shielded h₅ hv hw H x hk
  simpa only [f,g,Finset.sum_sub_distrib] using Rate.sum _ _ he

variable {hc : Away C} {M' : CircuitFamily N (m+1) j}

theorem TruncatedComparison.rate_of_shielded (h₅ : 5 ≤ N)
    (hv : ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
      (Y.anchorCuts U S w).card = m+1 → ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) (H : Surrounds D (adjusted M' hc))
    (ht : Y.TruncatedComparison M' r F Z σ η U hc D x) :
    Rate (target (m+1)) (fun h s => Y.leadingTrace (m+1) r F Z σ η U (adjusted M' hc) D x h s -
      h^(((m:ℝ)+1)/2-1) • M'.geometric C h (s • x)) := by
  obtain ⟨k,hk,he⟩ := ht
  obtain ⟨A,hA⟩ := (trace_truncation_of_shielded h₅ hv H F x hk).add he
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha (hh : 0 < h) s hs
  simpa only [sum_contribution M' C _ hh,sub_add_sub_cancel,Nat.cast_succ] using ha s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors
