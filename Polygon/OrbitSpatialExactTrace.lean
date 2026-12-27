import Polygon.OrbitSpatialExactRate

/-! # The complete signed trace at exactly the target number of visits

All strict factors become finite polynomials in the inverse frequency.
No exact retarded cone kernel remains in the comparison trace. -/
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

variable {m j : ℕ} [NeZero m] {M : CircuitFamily N m j} {U : Y.Anchors}
    {r η q : ℝ} {σ : Accuracy P} {k : ℕ}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

def truncatedLeading (Y : Mesh P) (m : ℕ) (U : Y.Anchors) (Z : Slab) (C D : Cutoff)
    (x : space N) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (k : ℕ) (h s : ℝ) :=
  let X := U S w
  let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
  if (Y.anchorCuts U S w).card = m then
    if hs : ∀ i, i ∉ J → Y.Shielded Z S w i then
      ∑ l ∈ Y.stationarySheets S w X,
        Y.truncatedValue Z S w X J (seriesBundle hs) l C D x (truncationOrder S k) h s
    else 0
  else 0

theorem leading_truncation (h₅ : 5 ≤ N) (hv : ShieldedTerms Y r Z σ η U M)
    (hw : w ∈ Y.tipSlots r Z σ η S) (H : Surrounds D C) (x : space N) (hk : q ≤ k) :
    Rate q (fun h s => Y.leadingValue m U Z C D x S w h s -
      Y.truncatedLeading m U Z C D x S w k h s) := by
  by_cases hc : (Y.anchorCuts U S w).card = m
  · let X := U S w
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
    by_cases ha : Y.ActiveSlot U S w
    · obtain ⟨l,hl⟩ := ha
      obtain ⟨_,_,_,_,_,hs⟩ := active_leading hv hw hl hc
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

def truncatedTrace (Y : Mesh P) (m : ℕ) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) (C D : Cutoff)
    (x : space N) (k : ℕ) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.truncatedLeading m U Z C D x (F E) w k h s

theorem trace_truncation (h₅ : 5 ≤ N) (hv : ShieldedTerms Y r Z σ η U M)
    (H : Surrounds D C) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (x : space N) (hk : q ≤ k) :
    Rate q (fun h s => Y.leadingTrace m r F Z σ η U C D x h s -
      Y.truncatedTrace m r F Z σ η U C D x k h s) := by
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.leadingValue m U Z C D x (F E) w h s
  let g E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.truncatedLeading m U Z C D x (F E) w k h s
  refine signed_rate f g fun E => ?_
  have he (w : Y.SlotWord (F E)) (hw : w ∈ Y.tipSlots r Z σ η (F E)) :=
    leading_truncation h₅ hv hw H x hk
  simpa only [f,g,Finset.sum_sub_distrib] using Rate.sum _ _ he

end Mesh
end Polygon.Transfer.NormalForm.Sectors
