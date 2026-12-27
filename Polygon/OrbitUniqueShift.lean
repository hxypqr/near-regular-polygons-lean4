import Polygon.OrbitUniqueCircle
import Polygon.OrbitUniqueArm

/-! # Two parametrized cycles agree precisely for rotations of the marked legs -/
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
lemma Follows.match_spans (hf : Follows σ R D L f) (hg : Follows τ R E L g) (j : Fin m)
    (hh : ∀ i : Fin m, (span D (i+j).val : AddCircle L) =
      (span D j.val : AddCircle L) + (span E i.val : AddCircle L) → E.legs i = D.legs (i+j))
    (i : Fin m) : (span D (i+j).val : AddCircle L) =
      (span D j.val : AddCircle L) + (span E i.val : AddCircle L) := by
  suffices h : ∀ a : ℕ, (span D ((a : Fin m)+j).val : AddCircle L) =
      (span D j.val : AddCircle L) + (span E (a : Fin m).val : AddCircle L) by
    simpa only [Fin.cast_val_eq_self] using h i.val
  intro a
  induction a with
  | zero => simp [span]
  | succ a ih =>
    rw [Nat.cast_succ,add_right_comm (a : Fin m) 1 j,hf.span_next,hg.span_next,hh _ ih,ih,
      add_assoc]

theorem Follows.shift_iff (hf : Follows σ R D L f) (hg : Follows τ R E L g)
    (hn : 3 ≤ n) (hR : Regular n R) (x y : AddCircle L) :
    (∀ t : AddCircle L, AddCircle.liftIoc L 0 f (x+t) = AddCircle.liftIoc L 0 g (y+t)) ↔
      ∃ j : Fin m, x = y + (span D j.val : AddCircle L) ∧ ∀ i, E.legs i = D.legs (i+j) := by
  obtain ⟨p,hp,_⟩ := hf.route
  obtain ⟨q,hq,_⟩ := hg.route
  constructor
  · intro h
    have hv : AddCircle.liftIoc L 0 f (x + -y) = tip (E.legs 0).start := by
      rw [h,add_neg_cancel]
      simpa only [Fin.val_zero,show span E 0 = 0 by simp [span],AddCircle.coe_zero] using
        hg.vertex hn hR 0
    obtain ⟨j,hj⟩ := hf.vertex_time hn hR hv
    have hx : x = y + (span D j.val : AddCircle L) := by rw [←hj]; abel
    have hh (i : Fin m) (hi : (span D (i+j).val : AddCircle L) =
        (span D j.val : AddCircle L) + (span E i.val : AddCircle L)) :
        E.legs i = D.legs (i+j) := by
      apply Along.determines (hq i) (hp (i+j)) hn hR
      intro t ht he hd
      rw [←hg.at_arm hn hR (hq i) ⟨ht,he⟩,←hf.at_arm hn hR (hp (i+j)) ⟨ht,hd⟩,hi]
      have h₁ := (h ((span E i.val : AddCircle L) + (t : AddCircle L) - y)).symm
      rw [hx] at h₁
      convert h₁ using 2 <;> abel
    exact ⟨j,hx,fun i => hh i (hf.match_spans hg j hh i)⟩
  rintro ⟨j,hx,he⟩ t
  obtain ⟨i,s,hs,hi⟩ := hg.cover (y+t)
  have hb : Along R (D.legs (i+j)) (q i) := by rw [←he]; exact hq i
  have hs' : s ∈ Icc 0 ((D.legs (i+j)).length 0) := by
    rw [←he]
    exact ⟨hs.1,hs.2.le⟩
  have hxt : x + t = (span D (i+j).val : AddCircle L) + (s : AddCircle L) := by
    rw [hf.match_spans hg j (fun i _ => he i),add_assoc,←hi,hx]
    abel
  rw [hxt,hi,hf.at_arm hn hR hb hs',hg.at_arm hn hR (hq i) ⟨hs.1,hs.2.le⟩]

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
