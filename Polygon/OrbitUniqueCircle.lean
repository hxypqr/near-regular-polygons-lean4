import Polygon.OrbitUniqueSpan

/-! # Splitting the physical circle into the half-open arms of a circuit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Shear Shear.Billiard Ray
open scoped Classical Fin.CommRing
set_option maxHeartbeats 650000
variable {n m : ℕ} [NeZero n] [NeZero m] {R : Body} {L σ τ : ℝ}
    {D E : Circuit n m} {f g : ℝ → Plane} {A B : Leg n}

namespace FamilyCurve
variable [Fact (0 < L)]

omit [Fact (0 < L)] in
lemma Follows.span_next (h : Follows σ R D L f) (i : Fin m) :
    (span D (i+1).val : AddCircle L) =
      (span D i.val : AddCircle L) + ((D.legs i).length 0 : AddCircle L) := by
  have hs : (span D (i+1).val : AddCircle L) = (span D (i.val+1) : AddCircle L) := by
    by_cases hi : i.val + 1 < m
    · rw [Fin.val_add_one_of_lt' hi]
    have ht : i.val + 1 = m := by omega
    have he : i + 1 = 0 := by
      rw [←Fin.cast_val_eq_self i,←Nat.cast_one (R:=Fin m),←Nat.cast_add,ht,Fin.natCast_self]
    rw [he,Fin.val_zero,ht,h.full_span,AddCircle.coe_period]
    simp [span]
  rw [hs,span_step,AddCircle.coe_add,Fin.cast_val_eq_self]

lemma Follows.cover (h : Follows σ R D L f) (x : AddCircle L) :
    ∃ i : Fin m, ∃ t ∈ Ico 0 ((D.legs i).length 0),
      x = (span D i.val : AddCircle L) + (t : AddCircle L) := by
  let s := ((AddCircle.equivIco L 0) x).val
  have hs : s ∈ Ico 0 L := by
    simpa only [zero_add] using ((AddCircle.equivIco L 0) x).property
  have he : ∃ b : ℕ, s < span D b := ⟨m,by rw [h.full_span]; exact hs.2⟩
  let b := Nat.find he
  have hb : s < span D b := Nat.find_spec he
  have hm : b ≤ m := Nat.find_min' he (by rw [h.full_span]; exact hs.2)
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,show span D 0 = 0 by simp [span]] at hb
    exact hb.not_ge hs.1
  let i : Fin m := ⟨b-1,by omega⟩
  have hi : b = i.val + 1 := by simp [i, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  have hl : span D i.val ≤ s := le_of_not_gt (Nat.find_min he (show i.val < b by omega))
  rw [hi,span_step,Fin.cast_val_eq_self] at hb
  refine ⟨i,s - span D i.val,⟨by linarith,by linarith⟩,?_⟩
  rw [← AddCircle.coe_add,show span D i.val + (s - span D i.val) = s by ring]
  exact AddCircle.coe_equivIco.symm

lemma Follows.vertex (h : Follows σ R D L f) (hn : 3 ≤ n) (hR : Regular n R) (i : Fin m) :
    AddCircle.liftIoc L 0 f (span D i.val : AddCircle L) = tip (D.legs i).start := by
  obtain ⟨p,hp,_⟩ := h.route
  have hh := (hp i).arm hn hR
  simpa only [AddCircle.coe_zero,add_zero] using
    (h.at_arm hn hR (hp i) (show (0:ℝ) ∈ Icc 0 _ from ⟨le_rfl,hh.pos.le⟩)).trans hh.start

lemma Follows.vertex_time (h : Follows σ R D L f) (hn : 3 ≤ n) (hR : Regular n R)
    {x : AddCircle L} {v : Fin n} (he : AddCircle.liftIoc L 0 f x = tip v) :
    ∃ i : Fin m, x = (span D i.val : AddCircle L) := by
  obtain ⟨i,t,ht,rfl⟩ := h.cover x
  obtain ⟨p,hp,_⟩ := h.route
  rcases ht.1.eq_or_lt with ht'|ht'
  · exact ⟨i,by rw [←ht',AddCircle.coe_zero,add_zero]⟩
  rw [h.at_arm hn hR (hp i) ⟨ht.1,ht.2.le⟩] at he
  exact (((hp i).arm hn hR).noTip t ⟨ht',ht.2⟩ v he).elim

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
