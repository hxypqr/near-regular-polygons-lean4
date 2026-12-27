import Polygon.OrbitAbsentFlight

/-! # Increasing unwrapped clock for a cyclically merged schedule -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate Shear Shear.Billiard Ray
open scoped Classical
variable {R : Body} {L ℓ : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
namespace HexCurve
variable {p q x y v : Plane} {e j : Fin 6} {f g : ℝ → Plane} {a b d t : ℝ}

variable {E : Finset (Fin (P.n+1))}

def finish (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1)) (u : ℝ)
    (i : Fin (S.degree+1)) := u + (tick S.cuts i.val:ℝ) * P.t

lemma finish_mono (u : ℝ) : StrictMono (finish P S u) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast tick_strict S hij) P.pos) _

lemma finish_last (u : ℝ) : finish P S u (Fin.last S.degree) = u+L := by
  rw [finish,Fin.val_last,tick_last,Nat.cast_add,Nat.cast_one,add_mul,one_mul,P.duration]

lemma finish_zero (u : ℝ) : finish P S u 0 - elapsed P S 0 = u := by
  rw [finish,Fin.val_zero,tick_first,elapsed,TimeSlot.instant_eq,add_sub_cancel_right]

lemma finish_next (u : ℝ) (i : Fin S.degree) :
    finish P S u i.succ - elapsed P S i.succ = finish P S u i.castSucc := by
  rw [finish,finish,tick_next,Nat.cast_add,add_mul,Fin.val_castSucc,elapsed,TimeSlot.instant_eq]
  ring

lemma finish_le (u : ℝ) (i : Fin (S.degree+1)) : finish P S u i ≤ u+L := by
  rw [← finish_last (P:=P) (S:=S) u]
  exact (finish_mono u).monotone (Fin.le_last _)

lemma start_ge (u : ℝ) (i : Fin (S.degree+1)) :
    u ≤ finish P S u i - elapsed P S i := by
  cases i using Fin.cases with
  | zero => exact (finish_zero _).symm.le
  | succ j =>
    rw [finish_next]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) P.pos.le)

lemma disjoint_times (u : ℝ) {i j : Fin (S.degree+1)} (hij : i < j) :
    finish P S u i ≤ finish P S u j - elapsed P S j := by
  cases j using Fin.cases with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
  | succ j =>
    rw [finish_next]
    exact (finish_mono u).monotone (show i ≤ j.castSucc from Nat.le_of_lt_succ hij)

private lemma periodic (hf : f L = f 0) (ht : t ∈ Icc 0 L) :
    glue f f L (t+L) = glue f f L t := by
  rw [glue_right hf (by linarith [ht.1] : L ≤ t+L),add_sub_cancel_right,glue,if_pos ht.2]

theorem unwrap (A : Synced E S) (hf : f L = f 0) (ht : t ∈ Icc 0 L) :
    ∃ u ∈ Icc 0 L, ∀ i, A.read (sample P f t) i = glue f f L (finish P S u i) ∧
      A.read (sample P f t) (previous i) = glue f f L (finish P S u i - elapsed P S i) := by
  let v := t - ((1:ℝ)+A.offset) * P.t
  have hd (i) : finish P S v i = t + ((A.sites i).val.val:ℝ)*P.t := by
    rw [finish,A.register]
    unfold v
    push_cast
    ring
  have hlo (i) : 0 ≤ finish P S v i := by
    rw [hd]
    exact add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg _) P.pos.le)
  have hpre : ∃ u ∈ Icc 0 L, ∀ i, A.read (sample P f t) i = glue f f L (finish P S u i) := by
    rcases le_or_gt 0 v with hv|hv
    · have h₁ : 0 ≤ ((1:ℝ)+A.offset)*P.t := mul_nonneg (by positivity) P.pos.le
      exact ⟨v,⟨hv,(sub_le_self _ h₁).trans ht.2⟩,fun i => by rw [hd]; rfl⟩
    have hl := hlo (Fin.last S.degree)
    rw [finish_last] at hl
    refine ⟨v+L,⟨hl,by linarith⟩,fun i => ?_⟩
    rw [show finish P S (v+L) i = finish P S v i + L by unfold finish; ring]
    rw [periodic hf ⟨hlo i,by linarith [finish_le (P:=P) v i]⟩,hd]
    rfl
  obtain ⟨u,hu,he⟩ := hpre
  refine ⟨u,hu,fun i => ⟨he i,?_⟩⟩
  cases i using Fin.cases with
  | zero => rw [previous,Fin.cases_zero,he,finish_zero,finish_last,periodic hf hu]
  | succ j => rw [previous,Fin.cases_succ,he,finish_next]

end HexCurve
end Polygon.Transfer.NormalForm.Sectors
