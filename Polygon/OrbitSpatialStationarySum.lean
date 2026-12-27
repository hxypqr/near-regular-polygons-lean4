import Polygon.OrbitSpatialRadialControl
import Polygon.OrbitSpatialPlacedRadial
import Polygon.OrbitSpatialMixedTrace

/-! # Discard radial variations with the same angular test throughout the trace -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}

variable {S : Window.Schedule (P.n+1)} {X : Fin (S.degree+1) → Plane}
    {e : Fin (S.degree+1) → Fin N} {l : Fin (S.degree+1) → Beam.Image}
    {d η : ℝ} {Y : Mesh P} {Z : Slab} {σ : Accuracy P}


namespace Mesh
open scoped Classical

variable {w : Y.SlotWord S} {U : Y.Anchors} {ρ : Accuracy P}



def stationarySheets (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) :=
  (Y.retainedSheets S w X).filter fun l =>
    ∀ h : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X, ¬(CornerPlan.plan _ _ _ h).RadialChange

def stationarySum (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (X : Fin (S.degree+1) → Plane)
    (h s : ℝ) :=
  ∑ l ∈ Y.stationarySheets S w X, Y.mixedValue Z C D x S w X
    (directSet (Y.A.edge ∘ w) (elapsed P S) X) l h s

def FitsRadial (P : Subdivision hn hR L) (r : ℝ) (ρ : Accuracy P) :=
  ∀ S e X, Reference P r S e X → RadialControl P r S e X (ρ S e X)


theorem Placed.stationary_sum (hp : Y.Placed r Z σ η U)
    (hr : 0 < r) (hs : RefinesMixed P r ρ σ) (hu : FitsRadial P r ρ)
    (hw : w ∈ Y.tipSlots r Z σ η S) (hZ : Y.ShortPair Z η)
    (H : Surrounds D C) (hb : InBand C D η) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.mixedSum Z C D x S w (U S w) h s -
      Y.stationarySum Z C D x S w (U S w) h s) := by
  let e := Y.A.edge ∘ w
  let V := U S w
  let f := Y.mixedValue Z C D x S w V (directSet e (elapsed P S) V)
  let keep (l) := ∀ ha : l ∈ sheets e (elapsed P S) V, ¬(CornerPlan.plan _ _ _ ha).RadialChange
  have he (l) (hl : l ∈ Y.retainedSheets S w V) :
      Rate q (fun h s => f l h s - if keep l then f l h s else 0) := by
    by_cases hk : keep l
    · exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [hk]⟩
    simp only [if_neg hk,sub_zero]
    obtain ⟨ha,hloc,_⟩ := hp.radial hr hw hl
    have hv : (CornerPlan.plan _ _ _ ha).RadialChange := by
      by_contra h
      exact hk fun _ => h
    obtain ⟨href,_,hη,hc,_⟩ := hp S w hw
    obtain ⟨hd',hle,_⟩ := hs _ _ _ href
    exact hu _ _ _ href _ ha hloc hv Y Z w rfl (Finset.mem_filter.mp hw).1
      _ hd' hle.le hc (hZ.relax hη.le) H (hb.mono hη.le) x q
  simpa only [f,e,V,keep,mixedSum,stationarySum,stationarySheets,
    Finset.sum_filter,Finset.sum_sub_distrib] using Rate.sum _ _ he

end Mesh
end Polygon.Transfer.NormalForm.Sectors
