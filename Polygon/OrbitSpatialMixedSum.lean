import Polygon.OrbitSpatialMixedControl
import Polygon.OrbitSpatialMixedChange
import Polygon.OrbitHexWaveSommerfeldMixedFilter

/-! # Elimination of internal nonstationarity in plans with genuine corner cuts -/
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

open Cone.Slab.Slice
open scoped ContDiff

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {x : space N} {s d : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}

open CornerPlan
open scoped Classical


def stationaryInside (hn : 3 ≤ N) (hR : Regular N R) (e : Fin (n+1) → Fin N)
    (T : Fin (n+1) → ℝ) (V : Fin (n+1) → Plane) (l : Fin (n+1) → Beam.Image) :=
  ∀ hl : l ∈ sheets e T V, ¬(plan e T V hl).InternalChange hn hR

def retainedSheets (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (V : Fin (S.degree+1) → Plane) :=
  (sheets (Y.A.edge ∘ w) (elapsed P S) V).filter
    (stationaryInside hn hR (Y.A.edge ∘ w) (elapsed P S) V)

def mixedSum (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (V : Fin (S.degree+1) → Plane) (h s : ℝ) :=
  ∑ l ∈ Y.retainedSheets S w V, Y.mixedValue Z C D x S w V
    (directSet (Y.A.edge ∘ w) (elapsed P S) V) l h s

theorem mixed_sum_rate {η : ℝ} (H : Surrounds D C) (hc : Y.Centered S w V d)
    (hw : w ∈ Y.surviving r Z S) (hη : 0 < η) (hb : InBand C D η)
    (hs : Y.ShortPair Z η) (hd : η < d)
    (hm : MixedControl hn hR (Y.A.edge ∘ w) (elapsed P S) V d) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.slotIntegral Z C D x h s S w - Y.mixedSum Z C D x S w V h s) := by
  refine mixed_direct_filter H hc hw (hη.trans hd) (hb.mono hd.le) hm.1
    (hs.narrow hd.le S w V) (stationaryInside hn hR (Y.A.edge ∘ w) (elapsed P S) V) ?_ x q
  intro l hl h
  unfold stationaryInside at h
  push Not at h
  obtain ⟨ha,i,hi,hj,hc'⟩ := h
  refine ⟨i,?_,?_,hm.2 l hl i hc'⟩
  · simpa only [CornerPlan.plan,Finset.mem_compl,not_not] using hi
  · simpa only [CornerPlan.plan,Finset.mem_compl,not_not] using hj

end Mesh
end Polygon.Transfer.NormalForm.Sectors
