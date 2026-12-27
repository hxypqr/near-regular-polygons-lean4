import Polygon.OrbitMobileTraceErase
import Polygon.OrbitSpatialRestrictedOperators

/-! # Moving-gate trace on the fixed set of surviving words

The same signed list of cuts and the same set of coarse words work
for every direction, cutoff, ambient basis and order of decay. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

open scoped Classical
variable {S : Window.Schedule (P.n+1)}

/-- Insert support projections after each step without changing the loop trace. -/
theorem product_restricted (b : HilbertBasis ι ℂ Ambient)
    (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hc : Away C) (hd : Away D) (hh : 0 < h) (w : Y.SlotWord S) :
    spatialTrace b (F.product z hc hd h S w) =
      spatialTrace b (List.ofFn ((F.place z hz).restrictedOp Z C D z h S w)).prod := by
  rw [F.product_eq hz G hc hd hh,Mesh.chain_ofFn]
  exact ((F.place z hz).restricted_trace b hz.valid G hz.double hc hd hh (S:=S) w).symm

theorem discarded_slot (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (hc : Away C) (hd : Away D) (x : space N) (q : ℝ) (w : Y.SlotWord S) :
    Rate q (fun h s => Y.slotWeight r (S:=S) w * spatialTrace b (F.product (h • s • x) hc hd h S w) -
      if w ∈ Y.surviving r Z S then spatialTrace b (F.product (h • s • x) hc hd h S w) else 0) := by
  by_cases hf : ∀ i, ¬ Y.nearTip r (w i)
  · have hv : Y.slotWeight r (S:=S) w = 1 :=
      Finset.prod_eq_one fun i _ => if_neg (hf i)
    by_cases hm : Y.slotMiss Z S w
    · simpa [Mesh.surviving,hv,hm] using F.slot_rapid b hc hd x q w hm
    refine ⟨0,?_⟩
    filter_upwards with h s _
    simp [hv,Mesh.surviving,hf,hm]
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have hv : Y.slotWeight r (S:=S) w = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
  have hu : w ∉ Y.surviving r Z S := fun he => (Finset.mem_filter.mp he).2.1 i hi
  refine ⟨0,?_⟩
  filter_upwards with h s _
  simp [hv,hu]

def pruned (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.surviving r Z (T E), spatialTrace b (F.product (h • s • x) hc hd h (T E) w)

theorem pruned_error (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) (q : ℝ) :
    Rate q (fun h s => F.expanded b r T hc hd x h s - F.pruned b r T hc hd x h s) := by
  let f E (h s : ℝ) := ∑ w : Y.SlotWord (T E), Y.slotWeight r (S:=T E) w *
      spatialTrace b (F.product (h • s • x) hc hd h (T E) w)
  let g E (h s : ℝ) := ∑ w ∈ Y.surviving r Z (T E), spatialTrace b (F.product (h • s • x) hc hd h (T E) w)
  refine signed_rate f g fun E => ?_
  have he := Rate.sum Finset.univ _ (fun w _ => F.discarded_slot (S:=T E) b r hc hd x q w)
  simpa only [f,g,Finset.sum_sub_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter] using he

theorem expanded_rate (H : Y.ClearMesh r) :
    ∃ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (T E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          F.expanded b r T hc hd.away x h s) := by
  obtain ⟨T,hs,hT⟩ := F.schedule_rate H
  refine ⟨T,hs,?_⟩
  intro ι b C D hc hd x q
  obtain ⟨M,hM⟩ := (hT b hc hd x q).add (F.merge_rate b r T F.double.self_of_nhds.captures hc hd x q)
  refine ⟨M,?_⟩
  filter_upwards [hM,F.merged_expansion b r T hc hd.away x] with h hm he s hs'
  have ha := hm s hs'
  rw [he s hs',sub_add_sub_cancel] at ha
  exact ha

theorem pruned_rate (H : Y.ClearMesh r) :
    ∃ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (T E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          F.pruned b r T hc hd.away x h s) := by
  obtain ⟨T,hs,hT⟩ := F.expanded_rate H
  refine ⟨T,hs,?_⟩
  intro ι b C D hc hd x q
  simpa only [sub_add_sub_cancel] using (hT b hc hd x q).add (F.pruned_error b r T hc hd.away x q)

/-- Fixed coarse weights on all words, before off-front truncation. -/
theorem observed_expanded {m j : ℕ} [NeZero m] (B : CircuitFamily N m j)
    {P : Subdivision hn hR B.L} {Y : Mesh P} (F : Mobile Y Z)
    (H : Y.ClearMesh r) :
    ∃ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (T E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D (adjusted B hc)) (x : space N) (q : ℝ),
        Rate q (fun h s => B.unscaled C hn hR h (s • x) -
          F.expanded b r T (adjusted_away B hc) hd.away x h s) := by
  obtain ⟨T,hs,hT⟩ := F.expanded_rate H
  refine ⟨T,hs,?_⟩
  intro ι b C D hc hd x q
  simp_rw [observed B hn hR hc]
  exact hT b (adjusted_away B hc) hd x q

/-- Unscaled observation as a fixed finite sum of genuine products of
windowed propagators and moving even gates, modulo rapid decay. -/
theorem observed_pruned {m j : ℕ} [NeZero m] (B : CircuitFamily N m j)
    {P : Subdivision hn hR B.L} {Y : Mesh P} (F : Mobile Y Z)
    (H : Y.ClearMesh r) :
    ∃ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (T E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D (adjusted B hc)) (x : space N) (q : ℝ),
        Rate q (fun h s => B.unscaled C hn hR h (s • x) -
          F.pruned b r T (adjusted_away B hc) hd.away x h s) := by
  obtain ⟨T,hs,hT⟩ := F.pruned_rate H
  refine ⟨T,hs,?_⟩
  intro ι b C D hc hd x q
  simp_rw [observed B hn hR hc]
  exact hT b (adjusted_away B hc) hd x q

end Polygon.Transfer.NormalForm.Sectors.Mobile
