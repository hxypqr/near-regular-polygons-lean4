import Polygon.OrbitSpatialPlaced

/-! # Sum the partially developed mixed words with the original cut coefficients -/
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

variable {η : ℝ} {ρ σ : Accuracy P}


def mixedTrace (Y : Mesh P) (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) (C D : Cutoff)
    (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.mixedSum Z C D x (F E) w (U (F E) w) h s

theorem Placed.estimate {U : Y.Anchors} (hp : Y.Placed r Z σ η U)
    (ha : RefinesMixed P r ρ σ) (H : Surrounds D C) (hη : 0 < η)
    (hb : InBand C D η) (hs : Y.ShortPair Z η)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.tipSum r F Z σ η C D x h s - Y.mixedTrace r F Z σ η U C D x h s) := by
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.slotIntegral Z C D x h s (F E) w
  let g E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.mixedSum Z C D x (F E) w (U (F E) w) h s
  refine signed_rate f g fun E => ?_
  have he (w : Y.SlotWord (F E)) (hw : w ∈ Y.tipSlots r Z σ η (F E)) :
      Rate q (fun h s => Y.slotIntegral Z C D x h s (F E) w -
        Y.mixedSum Z C D x (F E) w (U (F E) w) h s) := by
    obtain ⟨hv,_,hd,hc,_⟩ := hp _ _ hw
    exact mixed_sum_rate H hc (Finset.mem_filter.mp hw).1 hη hb hs hd (ha _ _ _ hv).2.2.2 x q
  simpa only [f,g,Finset.sum_sub_distrib] using Rate.sum _ _ he

end Mesh
end Polygon.Transfer.NormalForm.Sectors

