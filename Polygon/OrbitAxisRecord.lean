import Polygon.OrbitAxisSeam

/-! # Physical contact record of the joined reflection word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


namespace Join
variable (J : G.Join)

theorem contact (H : G.Located R) (A : Arena (0:space n) R) (i : Fin (k+1)) :
    Contacts 0 (X i) (X i) (J.word i).reverse 0 := by
  have hf := J.fixed i
  have hs := J.short i
  cases hw : J.word i with
  | nil => exact .straight (dist_self _).le
  | cons j l =>
    rw [hw,List.length_cons] at hs
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    rw [hw] at hf
    change reflectSide j 0 (X i) = X i at hf
    have ht : Billiard.face (0:space n) j (movedSide j 0) = 0 := by
      rw [show movedSide j 0 = point (j+1) 0 - point j 0 from rfl,map_sub,
        (A.ends j).1,(A.ends j).2,sub_self]
    have he := congrArg (Billiard.face (0:space n) j) hf
    rw [reflectSide,map_sub,map_add,map_smul,ht,smul_zero,add_zero,map_sub,(A.ends j).1] at he
    have h := A.active (H.inside i) (show Billiard.face (0:space n) j (X i) = 1 by linarith)
    have hp := (h.resolve_left (H.off _ _)).resolve_left (H.off _ _)
    simpa only [List.reverse_singleton,add_zero] using
      Contacts.hit hp (dist_self _).le (Contacts.straight (dist_self _).le)

theorem route_contacts (H : G.Located R) (A : Arena (0:space n) R) (hy : G.Visible)
    (i : Fin (k+1)) (d : ℕ) (hd : ∀ j < d, i+(j:Fin (k+1))+1 ∉ G.cuts) :
    Contacts 0 (tip (e i+1)) (X (i+(d:Fin (k+1)))) (J.route i d)
      (radial e X i + segmentTime T i d) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,route,segmentTime,Finset.range_zero,Finset.sum_empty,radial]
    exact .straight (dist_comm ..).le
  | succ d ih =>
    have ht := hy _ (hd d (by omega))
    rw [previous_sub,add_sub_cancel_right] at ht
    have hl := (ih fun j hj => hd j (by omega)).append (J.contact H A _)
    rw [add_zero] at hl
    rw [Nat.cast_succ,←add_assoc i,segmentTime,Finset.sum_range_succ,←add_assoc]
    exact hl.append ht

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

theorem record (H : G.Located R) (A : Arena (0:space n) R) (hy : G.Visible) (i : Fin r) :
    ArmRecord (label hc i) (label hc (i+1)) (start hc i) (last hc i)
      (length hc i) (J.arm hc i) := by
  refine ⟨H.spaced.axis_length_pos hc i,H.off _ _,?_,J.straight_arm hc H i⟩
  have ht := (J.route_contacts H A hy _ _ (no_intermediate hc i)).append (J.contact H A _)
  rw [eq_sub_of_add_eq (CutOrder.arrival hc i),add_zero] at ht
  rw [pathWord_time hc i]
  simpa only [List.append_nil] using!
    ht.append (Contacts.straight (dist_comm (last hc i) (tip (label hc (i+1)))).le)

end Join

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
