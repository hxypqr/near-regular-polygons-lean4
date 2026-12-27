import Polygon.OrbitSpatialExactTrace
import Polygon.OrbitSpatialExactFamily

/-! # The signed trace after all normal variables have been integrated out -/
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

abbrev Charts (Y : Mesh P) :=
  ∀ S : Window.Schedule (P.n+1), Y.SlotWord S → ℝ → ℝ → SheetAtlas S

variable {m k : ℕ} {U : Y.Anchors} {r η : ℝ} {σ : Accuracy P} {T : Y.Charts}

def AxisControl (Y : Mesh P) (m : ℕ) (r : ℝ) (Z : Slab) (σ : Accuracy P)
    (η : ℝ) (U : Y.Anchors) (C D : Cutoff) (x : space N) (k : ℕ) (T : Y.Charts) :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w → (Y.anchorCuts U S w).card = m →
    let X := U S w
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
    let F := Y.stationarySheets S w X
    ∀ hs : ∀ i, i ∉ J → Y.Shielded Z S w i, ∃ B E : ℝ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
        (T S w h s).Valid F (fun l =>
          Y.pulledField Z S w X J (seriesBundle hs) l C D x (truncationOrder S k) h s) ∧
        Jet B E (marginal ((T S w h s).reduced F h))

def axisLeading (Y : Mesh P) (m : ℕ) (U : Y.Anchors) (Z : Slab) (T : Y.Charts)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (h s : ℝ) :=
  let J := directSet (Y.A.edge ∘ w) (elapsed P S) (U S w)
  if (Y.anchorCuts U S w).card = m ∧ Y.ActiveSlot U S w ∧
      ∀ i, i ∉ J → Y.Shielded Z S w i then
    axisWeight (S:=S) m (T S w h s) (Y.stationarySheets S w (U S w)) h
  else 0

theorem AxisControl.leading (H : Y.AxisControl m r Z σ η U C D x k T)
    (hw : w ∈ Y.tipSlots r Z σ η S) :
    Rate ((m:ℝ)/2) (fun h s => Y.truncatedLeading m U Z C D x S w k h s -
      Y.axisLeading m U Z T S w h s) := by
  by_cases hc : (Y.anchorCuts U S w).card = m
  · by_cases ha : Y.ActiveSlot U S w
    · by_cases ht : ∀ i, i ∉ directSet (Y.A.edge ∘ w) (elapsed P S) (U S w) → Y.Shielded Z S w i
      · obtain ⟨B,E,he⟩ := H S w hw ha hc ht
        simpa only [truncatedLeading,axisLeading,if_pos hc,dif_pos ht,
          if_pos (And.intro hc (And.intro ha ht))] using family_rate hc (T S w) he
      refine ⟨0,Eventually.of_forall fun _ _ _ => ?_⟩
      simp [truncatedLeading,axisLeading,hc,ht]
    have hz := Finset.not_nonempty_iff_eq_empty.mp ha
    refine ⟨0,Eventually.of_forall fun _ _ _ => ?_⟩
    simp [truncatedLeading,axisLeading,hc,hz,ha]
  exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [truncatedLeading,axisLeading,hc]⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
