import Polygon.OrbitSpatialExactAxis
import Polygon.OrbitSpatialExactComparison

/-! # Comparison with circuit contributions using only time and common frequency -/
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

open Longitudinal

variable {m j k : ℕ} {U : Y.Anchors} {r η : ℝ} {σ : Accuracy P} {T : Y.Charts}
    {M : CircuitFamily N (m+1) j} {hc : Away C}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

def axisTrace (Y : Mesh P) (m : ℕ) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) (T : Y.Charts) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.axisLeading m U Z T (F E) w h s

theorem AxisControl.trace (H : Y.AxisControl m r Z σ η U C D x k T)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) :
    Rate ((m:ℝ)/2) (fun h s => Y.truncatedTrace m r F Z σ η U C D x k h s -
      Y.axisTrace m r F Z σ η U T h s) := by
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E),
    Y.truncatedLeading m U Z C D x (F E) w k h s
  let g E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.axisLeading m U Z T (F E) w h s
  refine signed_rate f g fun E => ?_
  have he (w : Y.SlotWord (F E)) (hw : w ∈ Y.tipSlots r Z σ η (F E)) := H.leading hw
  simpa only [f,g,Finset.sum_sub_distrib] using Rate.sum _ _ he

def AxisComparison (Y : Mesh P) (M : CircuitFamily N (m+1) j) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (Z : Slab)
    (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) (hc : Away C) (D : Cutoff) (x : space N) :=
  ∃ (k : ℕ) (T : Y.Charts), target (m+1) ≤ k ∧
    Y.AxisControl (m+1) r Z σ η U (adjusted M hc) D x k T ∧
    Rate (target (m+1)) (fun h s => Y.axisTrace (m+1) r F Z σ η U T h s -
      ∑ i, contribution C M.L (M.circuits i) h (s • x))

theorem AxisComparison.truncated (H : Y.AxisComparison M r F Z σ η U hc D x) :
    Y.TruncatedComparison M r F Z σ η U hc D x := by
  obtain ⟨k,T,hk,hc,ha⟩ := H
  have hl : target (m+1) ≤ ((m+1:ℕ):ℝ)/2 := by unfold target; linarith
  refine ⟨k,hk,?_⟩
  simpa only [sub_add_sub_cancel] using ((hc.trace F).lower hl).add ha

end Mesh
end Polygon.Transfer.NormalForm.Sectors
