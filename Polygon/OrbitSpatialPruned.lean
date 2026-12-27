import Polygon.OrbitSpatialSimultaneous
import Polygon.OrbitHexWaveSommerfeldTwoTimes

/-! # Remove corner masks and off-front time steps from the scalar expansion -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

open scoped Classical
variable {S : Window.Schedule (P.n+1)} {Z : Slab}

theorem discarded_slot (r : ℝ) (hc : Away C) (hd : Away D) (x : space N) (q : ℝ)
    (w : Y.SlotWord S) :
    Rate q (fun h s => Y.slotWeight r (S:=S) w * Y.slotIntegral Z C D x h s S w -
      if w ∈ Y.surviving r Z S then Y.slotIntegral Z C D x h s S w else 0) := by
  by_cases hf : ∀ i, ¬ Y.nearTip r (w i)
  · have hv : Y.slotWeight r (S:=S) w = 1 :=
      Finset.prod_eq_one fun i _ => if_neg (hf i)
    by_cases hm : Y.slotMiss Z S w
    · simpa [surviving,hv,hm] using Y.slot_rapid hc hd x q w hm
    refine ⟨0,?_⟩
    filter_upwards with h s _
    simp [hv,surviving,hf,hm]
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have hv : Y.slotWeight r (S:=S) w = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
  have hu : w ∉ Y.surviving r Z S := fun he => (Finset.mem_filter.mp he).2.1 i hi
  refine ⟨0,?_⟩
  filter_upwards with h s _
  simp [hv,hu]

def pruned (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.surviving r Z (F E), Y.slotIntegral Z C D x h s (F E) w

theorem pruned_error (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (hc : Away C) (hd : Away D) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.expanded r F Z C D x h s - Y.pruned r F Z C D x h s) := by
  let f E h s := ∑ w : Y.SlotWord (F E), Y.slotWeight r (S:=F E) w *
      Y.slotIntegral Z C D x h s (F E) w
  let g E h s := ∑ w ∈ Y.surviving r Z (F E), Y.slotIntegral Z C D x h s (F E) w
  refine signed_rate f g fun E => ?_
  have he := Rate.sum Finset.univ _ (fun w _ => Y.discarded_slot (S:=F E) (Z:=Z) r hc hd x q w)
  simpa only [f,g,Finset.sum_sub_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter] using he

theorem pruned_rate (H : Y.ClearMesh r) (hz : Confined Y.A P.radius (P.t+P.t) Z) :
    ∃ F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      ∀ {C D : Cutoff} (_ : Away C) (_ : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          Y.pruned r F Z C D x h s) := by
  obtain ⟨F,hF⟩ := Y.merged_rate H
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  refine ⟨F,?_⟩
  intro C D hc hd x q
  obtain ⟨M,hM⟩ := (hF b hz.captures hc hd x q).add (Y.pruned_error r F Z hc hd.away x q)
  refine ⟨M,?_⟩
  filter_upwards [hM,Y.merged_expansion b r F hz hc hd.away x] with h hm he s hs
  have ha := hm s hs
  rw [he s hs,sub_add_sub_cancel] at ha
  exact ha

end Mesh
end Polygon.Transfer.NormalForm.Sectors
