import Polygon.HeatSpectrumSupport

/-! # Rotation of the physical sampling schedule to vertex time -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Coherent.Moving
open Mesh CornerPlan Stage Unfold CutOrder CornerCutoff
open scoped Classical ContDiff Fin.CommRing
set_option maxHeartbeats 760000
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {E : Finset (Fin (P.n+1))}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {ℓ η : ℝ} {ρ : Accuracy P} {A : Stage.Spot Y Z ℓ η ρ S w}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}

namespace Hit

variable {M : ℕ} [NeZero M] {s : Finset (Fin M)}

lemma blocks (hc : s.card = r) (j : Fin M) :
    ∃ i : Fin r, ∃ d : ℕ, d ≤ between hc i ∧ j = atSlot hc i + (d:Fin M) := by
  let b := (j-atSlot hc 0).val
  have hb : b < passed hc r := by rw [passed_total]; exact Fin.isLt _
  suffices hh : ∀ v, b < passed hc v → ∃ i : Fin r, ∃ d : ℕ, d ≤ between hc i ∧
      j = atSlot hc i + (d:Fin M) from hh _ hb
  intro v
  induction v with
  | zero => simp [passed]
  | succ v ih =>
    intro hv
    by_cases h : b < passed hc v
    · exact ih h
    rw [passed_succ] at hv
    refine ⟨v,b-passed hc v,by omega,?_⟩
    rw [←passed_arrival hc v,add_assoc,←Nat.cast_add,Nat.add_sub_of_le (by omega : passed hc v ≤ b)]
    simp [b]

def offset (P : Subdivision hn hR L) (H : Synced E S) (j : Fin (S.degree+1)) :
    AddCircle L := (((H.sites j).val.val:ℝ) * P.t : ℝ)


lemma offset_step (H : Synced E S) (j : Fin (S.degree+1)) :
    offset P H j = offset P H (previous j) + ↑(elapsed P S j) := by
  let v := -((1:ℝ)+H.offset)*P.t
  have he (i) : offset P H i = ↑(Stage.finish P S v i) := by
    unfold offset
    rw [Stage.finish,H.register]
    congr 1
    unfold v
    push_cast
    ring
  rw [he,he]
  cases j using Fin.cases with
  | zero =>
    rw [previous,Fin.cases_zero,finish_last,AddCircle.coe_add,AddCircle.coe_period,add_zero,
      ← AddCircle.coe_add,← sub_eq_iff_eq_add.mp (finish_zero (P:=P) (S:=S) v)]
  | succ i =>
    rw [previous,Fin.cases_succ,←AddCircle.coe_add,←finish_next v i,sub_add_cancel]

lemma offset_add (H : Synced E S) (j : Fin (S.degree+1)) (d : ℕ) :
    offset P H (j + d) = offset P H j + ↑(segmentTime (elapsed P S) j d) := by
  induction d with
  | zero => simp [segmentTime]
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc,offset_step,previous_sub,add_sub_cancel_right,ih,
      segmentTime,segmentTime,Finset.sum_range_succ,AddCircle.coe_add,add_assoc]

variable {C : CornerPlan e (elapsed P S) X} (hc : C.cuts.card = r)

def origin (H : Synced E S) : AddCircle L :=
  ↑(CornerPlan.radial e X (atSlot hc 0)) - offset P H (atSlot hc 0)

lemma arm_time (H : Synced E S) {D : Circuit n r}
    (ht : ∀ i, (D.legs i).length 0 = CornerPlan.length hc i) (i : Fin r) :
    origin hc H + offset P H (atSlot hc i) =
      ↑(FamilyCurve.span D i.val) + (↑(CornerPlan.radial e X (atSlot hc i)) : AddCircle L) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
   induction i using Fin.induction with
   | zero => simp [origin,FamilyCurve.span]
   | succ i ih =>
     let j := i.castSucc
     have hj : j+1 = i.succ := Fin.ext (by rw [next_val,if_pos (show j.val+1 < _ by exact i.succ.isLt)]; rfl)
     have ha := offset_add (P:=P) H (atSlot hc j) (between hc j + 1)
     rw [Nat.cast_add,Nat.cast_one,← add_assoc,CutOrder.arrival,hj] at ha
     rw [ha,← add_assoc,ih,FamilyCurve.span,FamilyCurve.span,Fin.val_castSucc,Fin.val_succ,
         Finset.sum_range_succ,show (↑i.val:Fin (r+1)) = j from Fin.cast_val_eq_self j,
         ht,CornerPlan.length,hj]
     change _ + (↑(charge hc (elapsed P S) j) : AddCircle L) = _
     simp only [AddCircle.coe_sub,AddCircle.coe_add,j]
     abel

lemma slot_time (H : Synced E S) {D : Circuit n r}
    (ht : ∀ i, (D.legs i).length 0 = CornerPlan.length hc i) (i : Fin r) (d : ℕ) :
    origin hc H + offset P H (atSlot hc i + d) =
      ↑(FamilyCurve.span D i.val) +
        (↑(CornerPlan.radial e X (atSlot hc i) + segmentTime (elapsed P S) (atSlot hc i) d) : AddCircle L) := by
  rw [offset_add,← add_assoc,arm_time hc H ht,AddCircle.coe_add,add_assoc]

end Hit
end Polygon.Transfer.NormalForm.Sectors
