import Polygon.OrbitSpatialActive

/-! # Keep the unexpanded physical kernels between excess strict visits -/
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


def selectedValue (Y : Mesh P) (m : ℕ) (U : Y.Anchors) (Z : Slab) (C D : Cutoff)
    (x : space N) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (h s : ℝ) :=
  if (Y.anchorCuts U S w).card = m then Y.stationarySum Z C D x S w (U S w) h s
  else if Y.ActiveSlot U S w then Y.slotIntegral Z C D x h s S w else 0

theorem Placed.selected (hp : Y.Placed r Z σ η U)
    (hr : 0 < r) (ha : RefinesMixed P r ρ σ) (hu : FitsRadial P r ρ) (H : Surrounds D C)
    (hη : 0 < η) (hb : InBand C D η) (hs : Y.ShortPair Z η)
    (hw : w ∈ Y.tipSlots r Z σ η S) (m : ℕ) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.mixedSum Z C D x S w (U S w) h s -
      Y.selectedValue m U Z C D x S w h s) := by
  have hh := hp.stationary_sum hr ha hu hw hs H hb x q
  unfold selectedValue
  by_cases he : (Y.anchorCuts U S w).card = m
  · simpa only [if_pos he] using hh
  simp only [if_neg he]
  by_cases he' : Y.ActiveSlot U S w
  · obtain ⟨hv,_,hd,hc,_⟩ := hp _ _ hw
    obtain ⟨A,hA⟩ := mixed_sum_rate H hc (Finset.mem_filter.mp hw).1 hη hb hs hd
      (ha _ _ _ hv).2.2.2 x q
    refine ⟨A,?_⟩
    filter_upwards [hA] with h he'' s hs'
    rw [if_pos he',norm_sub_rev]
    exact he'' s hs'
  have hz := Finset.not_nonempty_iff_eq_empty.mp he'
  simpa only [if_neg he',stationarySum,hz,Finset.sum_empty] using hh

end Mesh
end Polygon.Transfer.NormalForm.Sectors

