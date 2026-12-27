import Polygon.OrbitAxisRecord

/-! # Cutting an arm at any of its intermediate sampling sites -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical Fin.CommRing
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}
open Shear Shear.Billiard Ray


namespace CornerPlan.Join
open CutOrder
variable {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {X : Fin (k+1) → Plane}
    {G : CornerPlan e T X} (J : G.Join) (H : G.Located R) (A : Arena (0:space n) R)
    (hy : G.Visible)

include H A hy in
theorem suffix (i : Fin (k+1)) (d d' : ℕ) (hs : d ≤ d')
    (hd : ∀ j < d', i+(j:Fin (k+1))+1 ∉ G.cuts) :
    ∃ v t, J.route i d' = J.route i d ++ v ∧
      segmentTime T i d' = segmentTime T i d + t ∧
      Contacts 0 (X (i+(d:Fin (k+1)))) (X (i+(d':Fin (k+1)))) v t := by
  induction d', hs using Nat.le_induction with
  | base => exact ⟨[],0,(List.append_nil _).symm,(add_zero _).symm,.straight (dist_self _).le⟩
  | succ j _ ih =>
    obtain ⟨v,t,he,ht,hv⟩ := ih (fun l hl => hd l (by omega))
    have h' := hv.append (J.contact H A _)
    rw [add_zero] at h'
    have hh := hy _ (hd j (by omega))
    rw [previous_sub,add_sub_cancel_right] at hh
    rw [route,he,List.append_assoc,List.append_assoc,Nat.cast_succ,←add_assoc i,←List.append_assoc v]
    refine ⟨_,_,rfl,?_,h'.append hh⟩
    rw [segmentTime,Finset.sum_range_succ,←segmentTime,ht,add_assoc]

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

include H A hy in
theorem split_at (i : Fin r) (d : ℕ) (hd : d ≤ between hc i) :
    let j := atSlot hc i
    let s := radial e X j + segmentTime T j d
    ∃ v t, J.arm hc i = J.route j d ++ v ∧ length hc i = s+t ∧
      Contacts 0 (X (j+(d:Fin (k+1)))) (tip (label hc (i+1))) v t := by
  dsimp only
  obtain ⟨v,t,he,ht,hv⟩ := J.suffix H A hy _ _ _ hd (no_intermediate hc i)
  have h := hv.append (J.contact H A _)
  rw [add_zero,eq_sub_of_add_eq (CutOrder.arrival hc i)] at h
  have hh := h.append (Contacts.straight (z:=(0:space n))
    (dist_comm (last hc i) (tip (label hc (i+1)))).le)
  rw [List.append_nil] at hh
  rw [arm,he,List.append_assoc,pathWord_time hc i,ht]
  exact ⟨_,_,rfl,by ring,hh⟩

end CornerPlan.Join
end Polygon.Transfer.NormalForm.Sectors
