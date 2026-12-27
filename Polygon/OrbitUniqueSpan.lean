import Polygon.OrbitStageHex

/-! # Coordinates of a marked arm on the physical time circle -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Shear Shear.Billiard Ray
open scoped Classical Fin.CommRing
set_option maxHeartbeats 650000
variable {n m : ℕ} [NeZero n] [NeZero m] {R : Body} {L σ τ : ℝ}
    {D E : Circuit n m} {f g : ℝ → Plane} {A B : Leg n}


theorem HexCurve.Follows.family {D : Circuit 6 3} (h : HexCurve.Follows R D L f) :
    FamilyCurve.Follows 1 R D L f := by
  refine ⟨h.length,?_,h.chain.pos,h.chain.continuous,h.chain.start,h.chain.finish,h.chain.inBody,
    h.chain.gap⟩
  obtain ⟨p,hp,hf⟩ := h.route
  refine ⟨p,fun i => ?_,?_⟩
  · obtain ⟨q,hq,he⟩ := hp i
    exact ⟨q,Stage.hex_record hq,he⟩
  · simpa only [FamilyCurve.cycle,FamilyCurve.span,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,Nat.cast_one,Nat.cast_zero,show (↑(1+1:ℕ) : Fin 3) = 2 by decide,HexCurve.cycle] using hf

namespace FamilyCurve

theorem Along.unique (hf : Along R A f) (hg : Along R A g) : f = g := by
  obtain ⟨x,hx,hx'⟩ := hf
  obtain ⟨y,hy,hy'⟩ := hg
  rw [hx',hy',Stage.recorded_unique hx hy]

lemma Recorded.trip {p v q : Plane} {t : ℝ} {w : List (Fin n)} (hq : q ∈ R.pts.extremePoints ℝ)
    (h : Recorded R q w p v t f) : Trip 0 R q p v t w := by
  induction w generalizing p v t f with
  | nil => exact .stop h.1 h.2.1 hq
  | cons j l ih =>
    obtain ⟨s,g,hs,hv,hg,_⟩ := h
    exact .step hs hv (ih hg)

theorem Along.trajectory (h : Along R A f) (hn : 3 ≤ n) (hR : Regular n R) :
    Trajectory R A 0 := by
  obtain ⟨g,hg,_⟩ := h
  exact hg.trip ((regular hn hR).vertex _)

theorem Along.arm (h : Along R A f) (hn : 3 ≤ n) (hR : Regular n R) :
    Arm n R (tip A.start) (tip A.finish) (A.length 0) f := by
  obtain ⟨g,hg,ha⟩ := along hn hR (h.trajectory hn hR)
  exact (hg.unique h) ▸ ha

lemma span_step (D : Circuit n m) (l : ℕ) :
    span D (l+1) = span D l + (D.legs (l : Fin m)).length 0 :=
  Finset.sum_range_succ _ _

lemma span_mono (D : Circuit n m) : StrictMono (span D) := by
  refine strictMono_nat_of_lt_succ fun l => ?_
  rw [span_step]
  exact lt_add_of_pos_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr (D.legs (l : Fin m)).nonzero))

lemma Follows.full_span (h : Follows σ R D L f) : span D m = L := by
  rw [← h.length,totalLength,span]
  exact (Fin.sum_univ_eq_sum_range (fun i => (D.legs (i : Fin m)).length 0) m).symm.trans
    (Finset.sum_congr rfl (fun i _ => by simp))

private lemma at_interval (D : Circuit n m) (p : Fin m → ℝ → Plane)
    (ha : ∀ i, Arm n R (tip (D.legs i).start) (tip (D.legs i).finish)
      ((D.legs i).length 0) (p i))
    (l b : ℕ) (hb : b ≤ l) {t : ℝ} (ht : t ∈ Icc 0 ((D.legs (b : Fin m)).length 0)) :
    cycle D p l (span D b + t) = p (b : Fin m) t := by
  induction l with
  | zero =>
    obtain rfl : b = 0 := by omega
    simp [cycle,span]
  | succ l ih =>
    rw [cycle]
    rcases hb.eq_or_lt with rfl|hb
    · have e := cycle_chain D p (σ:=0) (fun i => (ha i).chain (ha i).pos.le) l
      rw [HexCurve.glue_right (e.finish.trans (ha _).start.symm)
         (le_add_of_nonneg_right ht.1),add_sub_cancel_left]
    have hle : span D b + t ≤ span D (l+1) := calc
      _ ≤ span D (b+1) := by rw [span_step]; exact add_le_add_right ht.2 _
      _ ≤ _ := (span_mono D).monotone hb
    rw [HexCurve.glue,if_pos hle]
    exact ih (by omega)

variable [Fact (0 < L)]

lemma Follows.lift_at (h : Follows σ R D L f) {s : ℝ} (hs : s ∈ Icc 0 L) :
    AddCircle.liftIoc L 0 f (s : AddCircle L) = f s := by
  rcases hs.1.eq_or_lt with h₁|h₁
  · subst s
    rw [AddCircle.coe_zero,← AddCircle.coe_period L,
      AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using
        (show L ∈ Ioc 0 L from ⟨h.chain.pos,le_rfl⟩)),h.chain.finish,h.chain.start]
  exact AddCircle.liftIoc_coe_apply ⟨h₁,by simpa using hs.2⟩

theorem Follows.at_arm (hf : Follows σ R D L f) (hn : 3 ≤ n) (hR : Regular n R)
    {i : Fin m} {g : ℝ → Plane} (ha : Along R (D.legs i) g)
    {t : ℝ} (ht : t ∈ Icc 0 ((D.legs i).length 0)) :
    AddCircle.liftIoc L 0 f ((span D i.val : AddCircle L) + (t : AddCircle L)) = g t := by
  have h₁ : span D i.val + t ∈ Icc 0 L := by
    have hs := (span_mono D).monotone (Nat.zero_le i.val)
    rw [show span D 0 = 0 by simp [span]] at hs
    have hu := (span_mono D).monotone (show i.val+1 ≤ m from i.isLt)
    rw [hf.full_span,span_step,Fin.cast_val_eq_self] at hu
    exact ⟨add_nonneg hs ht.1,(add_le_add le_rfl ht.2).trans hu⟩
  rw [←AddCircle.coe_add,hf.lift_at h₁]
  obtain ⟨p,hp,rfl⟩ := hf.route
  have hh := at_interval D p (fun j => (hp j).arm hn hR) (m-1) i.val (by omega) (t:=t)
  rw [Fin.cast_val_eq_self] at hh
  rw [hh ht,(hp i).unique ha]

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
