import Polygon.OrbitStagePassage

/-! # Observation times for periodic paths with velocities -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open HexCurve (glue_right)
open Hexagon Hexagon.Physical
open FamilyCurve (sample)
variable {f g : ℝ → Plane} {a b d t : ℝ}

variable {E : Finset (Fin (P.n+1))}

def observe (A : Synced E S) (X : Fin (P.n+1) → Plane) (i : Fin (S.degree+1)) :=
  X (A.sites i).val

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
    HexCurve.glue f f L (t+L) = HexCurve.glue f f L t := by
  rw [glue_right hf (by linarith [ht.1] : L ≤ t+L),add_sub_cancel_right,HexCurve.glue,if_pos ht.2]

theorem unwrap (A : Synced E S) (hf : f L = f 0) (ht : t ∈ Icc 0 L) :
    ∃ u ∈ Icc 0 L, ∀ i, observe A (sample P f t) i = HexCurve.glue f f L (finish P S u i) ∧
      observe A (sample P f t) (previous i) = HexCurve.glue f f L (finish P S u i - elapsed P S i) := by
  let v := t - ((1:ℝ)+A.offset) * P.t
  have hd (i) : finish P S v i = t + ((A.sites i).val.val:ℝ)*P.t := by
    rw [finish,A.register]
    unfold v
    push_cast
    ring
  have hlo (i) : 0 ≤ finish P S v i := by
    rw [hd]
    exact add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg _) P.pos.le)
  have hpre : ∃ u ∈ Icc 0 L, ∀ i, observe A (sample P f t) i = HexCurve.glue f f L (finish P S u i) := by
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


def LocalPath (n : ℕ) [NeZero n] (R : Body) (L d : ℝ) (f : ℝ → Plane) : Prop :=
  f L = f 0 ∧ ∃ v : ℝ → Plane, (∀ t ∈ Icc 0 L, v (t+L) = v t) ∧
    ∀ s t, 0 ≤ s → t ≤ L + L → s < t → t-s ≤ d →
      HexCurve.glue f f L s ∈ interior R.pts → HexCurve.glue f f L t ∈ interior R.pts →
      Segment n (HexCurve.glue f f L s) (HexCurve.glue f f L t) (v s) (v t) (t-s)

theorem LocalPath.read (h : LocalPath n R L d f) (hd : P.t+P.t ≤ d)
    (A : Synced E S) (ht : t ∈ Icc 0 L)
    (hi : ∀ i, observe A (sample P f t) i ∈ interior R.pts) :
    Kinematic P S (observe A (sample P f t)) := by
  obtain ⟨h₀,v,hv,hh⟩ := h
  obtain ⟨u,hu,he⟩ := unwrap A h₀ ht
  refine ⟨v ∘ finish P S u,fun i => ?_⟩
  have hv' : v (finish P S u (previous i)) = v (finish P S u i - elapsed P S i) := by
    cases i using Fin.cases with
    | zero => rw [previous,Fin.cases_zero,finish_zero,finish_last,hv u hu]
    | succ j => rw [previous,Fin.cases_succ,finish_next]
  rw [Function.comp_apply,Function.comp_apply,hv',(he i).2,(he i).1]
  have h₁ := hi (previous i)
  have h₂ := hi i
  rw [(he i).2] at h₁
  rw [(he i).1] at h₂
  have hm : elapsed P S i ≤ d := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have ht := hh _ _ (hu.1.trans (start_ge u i))
    ((finish_le u i).trans (by linarith [hu.2])) (sub_lt_self _ (elapsed_pos S i))
    (by rwa [sub_sub_cancel]) h₁ h₂
  rwa [sub_sub_cancel] at ht

theorem fit [NeZero m] {B : CircuitFamily n m k} {Q : Subdivision hn hR B.L}
    {T : Finset (Fin (Q.n+1)) → Window.Schedule (Q.n+1)}
    {A : PhysicalSamples B Q ℓ T} (h : ∀ i, LocalPath n R B.L (Q.t+Q.t) (A.route i)) :
    Fitted A := by
  intro E he i t ht hi
  exact (h i).read le_rfl (A.ordered E he) ⟨ht.1.le,ht.2.le⟩ hi

theorem fit_hex {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {A : HexSamples P ℓ T} (h : ∀ i, LocalPath 6 R (baseLength (trials j)) (P.t+P.t) (A.route i)) :
    HexFitted A := by
  intro E he i t ht V hi
  exact (h i).read le_rfl (A.ordered E he) ⟨ht.1.le,ht.2.le⟩ hi

end Stage
end Polygon.Transfer.NormalForm.Sectors
