import Polygon.OrbitSpatialDirectRapid

/-! # Discard every summand outside the prescribed neighborhoods of true corner arrivals -/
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

open scoped Classical

def tipSlots (Y : Mesh P) (r : ℝ) (Z : Slab) (ρ : Accuracy P) (η : ℝ)
    (S : Window.Schedule (P.n+1)) :=
  (Y.surviving r Z S).filter (Y.MeetsTip r ρ η S)

def tipSum (Y : Mesh P) (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (ρ : Accuracy P) (η : ℝ) (C D : Cutoff) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.tipSlots r Z ρ η (F E), Y.slotIntegral Z C D x h s (F E) w

theorem tip_error {ρ : Accuracy P} {η : ℝ}
    (H : Surrounds D C) (ha : SeparatedSlots Y r Z ρ η C D)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.pruned r F Z C D x h s - Y.tipSum r F Z ρ η C D x h s) := by
  let f E h s := ∑ w ∈ Y.surviving r Z (F E), Y.slotIntegral Z C D x h s (F E) w
  let g E h s := ∑ w ∈ Y.tipSlots r Z ρ η (F E), Y.slotIntegral Z C D x h s (F E) w
  refine signed_rate f g fun E => ?_
  have hb (w : Y.SlotWord (F E)) (hw : w ∈ Y.surviving r Z (F E)) :
      Rate q (fun h s => Y.slotIntegral Z C D x h s (F E) w -
        if Y.MeetsTip r ρ η (F E) w then Y.slotIntegral Z C D x h s (F E) w else 0) := by
    by_cases he : Y.MeetsTip r ρ η (F E) w
    · exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [he]⟩
    have ht := (ha _ _ hw).resolve_left he
    simpa only [if_neg he,sub_zero] using ht.rapid H hw x q
  simpa only [f,g,tipSlots,Finset.sum_filter,Finset.sum_sub_distrib] using Rate.sum _ _ hb

end Mesh
end Polygon.Transfer.NormalForm.Sectors

