import Polygon.OrbitAxisWord

/-! # The actual direct images constitute a physical arm

Interior stationary samples require no inserted reflection. Consequently
unfolding the consecutive chosen images gives an exact contact spelling,
including its signs, endpoints and length. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


def Visible (G : CornerPlan e T X) : Prop :=
  ∀ i ∉ G.cuts, Contacts 0 (X (previous i)) (X i) (developments e G.image i) (T i)

theorem visible_of_near {L : ℝ} {hn : 3 ≤ n} {hR : Regular n R} {P : Subdivision hn hR L}
    {Y : Mesh P} {S : Window.Schedule (P.n+1)} {a : Y.SlotWord S}
    {V : Fin (S.degree+1) → Plane} {G : CornerPlan (Y.A.edge ∘ a) (elapsed P S) V}
    (h₅ : 5 ≤ n) (H : G.Located R) (hc : ∀ i, dist (V i) (Y.A.c (a i)) ≤ P.radius) :
    G.Visible := by
  have h := (Billiard.nearby hn hR).self_of_nhds
  have h' := (Tail.Fan.normal_data hn hR).self_of_nhds
  intro i hi
  have hp := Y.fine.valid.self_of_nhds.patch h' (a i)
  have hd := ((eventually_obtuse h₅).self_of_nhds (Y.A.edge (a i))).2
  have ht : elapsed P S i < 2*P.radius := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.short,P.pos]
  have hm : (G.image i).2 ∈ arrivals
      (readings (Y.A.edge (a i)) (V (previous i)) (V i) 0 (G.image i).1) (elapsed P S i) :=
    (Finset.mem_sigma.mp (G.direct i hi)).2
  have hv (j) : V j ∈ (body hn hR 0).pts := by rw [regular_zero hn hR]; exact H.inside j
  exact (terminal_contacts h h' hp hd (hv _) (hv _) (H.off _ _) (H.off _ _)
    (by linarith [hc i]) hm).2

lemma Located.straight_step (H : G.Located R) (i : Fin (k+1)) (hi : i+1 ∉ G.cuts) :
    Straight 0 (developments e G.image (i+1))
      (X i) (G.leaving i) (X (i+1)) (G.entering (i+1)) (T (i+1)) := by
  have ht := H.direct_time (i+1) hi
  rw [previous_sub,add_sub_cancel_right] at ht
  rw [←ht,leaving,entering,after,before,if_neg hi,if_neg hi,previous_sub,add_sub_cancel_right]
  exact Straight.segment 0 (developments e G.image (i+1)) (X i) (X (i+1))

def segmentTime (T : Samples k) (i : Fin (k+1)) (d : ℕ) :=
  ∑ j ∈ Finset.range d, T (i+(j:Fin (k+1))+1)

theorem Located.along (H : G.Located R) (hv : ¬ G.Varies R) (hx : ∀ i, X i ∈ interior R.pts)
    (i : Fin (k+1)) (hi : i ∈ G.cuts) (d : ℕ)
    (hd : ∀ j < d, i+(j:Fin (k+1))+1 ∉ G.cuts) :
    Straight 0 (G.pathPrefix i d) (tip (e i+1)) (G.entering i)
      (X (i+(d:Fin (k+1)))) (G.entering (i+(d:Fin (k+1))))
      (radial e X i + segmentTime T i d) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pathPrefix,segmentTime,Finset.range_zero,Finset.sum_empty,
      entering,before,if_pos hi,radial]
    exact Straight.segment 0 [] _ _
  | succ d ih =>
    have ht := H.straight_step _ (hd d (by omega))
    rw [←H.align hv (hx _)] at ht
    rw [Nat.cast_succ,←add_assoc i,segmentTime,Finset.sum_range_succ,←add_assoc]
    exact (ih fun j hj => hd j (by omega)).concat ht

theorem Visible.along (H : G.Visible) (i : Fin (k+1)) (d : ℕ)
    (hd : ∀ j < d, i+(j:Fin (k+1))+1 ∉ G.cuts) :
    Contacts 0 (tip (e i+1)) (X (i+(d:Fin (k+1)))) (G.pathPrefix i d)
      (radial e X i + segmentTime T i d) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pathPrefix,segmentTime,Finset.range_zero,Finset.sum_empty,
      radial]
    exact .straight (dist_comm ..).le
  | succ d ih =>
    have ht := H _ (hd d (by omega))
    rw [previous_sub,add_sub_cancel_right] at ht
    rw [Nat.cast_succ,←add_assoc i,segmentTime,Finset.sum_range_succ,←add_assoc]
    exact (ih fun j hj => hd j (by omega)).append ht

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

lemma pathWord_time (i : Fin r) : length hc i =
    (radial e X (atSlot hc i) + segmentTime T (atSlot hc i) (between hc i)) +
      dist (tip (label hc (i+1))) (last hc i) := by
  have ht := G.corner _ (marked hc (i+1))
  rw [cornerTime,previous_sub] at ht
  rw [length,charge,Finset.sum_range_succ,CutOrder.arrival,dist_comm (tip _)]
  unfold radial tip label last segmentTime
  linarith

theorem Located.straight_word (H : G.Located R) (hv : ¬ G.Varies R)
    (hx : ∀ i, X i ∈ interior R.pts) (i : Fin r) :
    Straight 0 (pathWord hc i) (point (label hc i) 0)
      (unitDir (start hc i - point (label hc i) 0)) (point (label hc (i+1)) 0)
      (unitDir (point (label hc (i+1)) 0 - last hc i)) (length hc i) := by
  have ht := H.along hv hx _ (marked hc i) _ (no_intermediate hc i)
  rw [eq_sub_of_add_eq (CutOrder.arrival hc i),H.align hv (hx (atSlot hc (i+1)-1)),
    leaving,after,sub_add_cancel,if_pos (marked hc _),entering,before,if_pos (marked hc _)] at ht
  rw [pathWord_time hc i]
  simpa only [List.append_nil] using!
    ht.concat (Straight.segment 0 [] (last hc i) (tip (label hc (i+1))))

theorem Located.word_record (H : G.Located R) (hv : ¬ G.Varies R)
    (hx : ∀ i, X i ∈ interior R.pts) (hy : G.Visible) (i : Fin r) :
    ArmRecord (label hc i) (label hc (i+1)) (start hc i) (last hc i)
      (length hc i) (pathWord hc i) := by
  refine ⟨H.spaced.axis_length_pos hc i,H.off _ _,?_,H.straight_word hc hv hx i⟩
  have ht := hy.along _ _ (no_intermediate hc i)
  rw [eq_sub_of_add_eq (CutOrder.arrival hc i)] at ht
  rw [pathWord_time hc i]
  simpa only [List.append_nil] using!
    ht.append (Contacts.straight (dist_comm (last hc i) (tip (label hc (i+1)))).le)

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
