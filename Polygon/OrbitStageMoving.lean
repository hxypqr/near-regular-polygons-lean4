import Polygon.OrbitStageClock

/-! # Synchronizing position and velocity on a merged periodic clock -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


open FamilyCurve (sample)
open HexCurve (glue_right)
variable {E : Finset (Fin (P.n+1))}

def Linked (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (X V : Fin (S.degree+1) → Plane) :=
  ∀ i, Segment n (X (previous i)) (X i) (V (previous i)) (V i) (elapsed P S i)

def Span (n : ℕ) [NeZero n] (x y v : Plane) (a : ℝ) :=
  (0 < a → ∃ v', Segment n x y v v' a) ∧
  (a < 0 → ∃ v', Segment n y x v' v (-a)) ∧
  (a = 0 → x = y)

def Wrap (L t s a : ℝ) :=
  a = s-t ∨ a = s-t-L ∨ a = s-t+L

def Moves (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (Y : ℝ → Fin (S.degree+1) → Plane) :=
  ∀ t ∈ Icc 0 L, (∀ i, Y t i ∈ interior R.pts) →
    ∃ V, Linked P S (Y t) V ∧
      ∀ s ∈ Icc 0 L, (∀ i, Y s i ∈ interior R.pts) → ∀ a, |a| ≤ P.t → Wrap L t s a →
        ∀ i, Span n (Y t i) (Y s i) (V i) a

private lemma periodic {f : ℝ → Plane} (hf : f L = f 0) (ht : t ∈ Icc 0 L) :
    glue f f L (t+L) = glue f f L t := by
  rw [glue_right hf (by linarith [ht.1] : L ≤ t+L),add_sub_cancel_right,glue,if_pos ht.2]

private theorem unwrap_all (A : Synced E S) (ht : t ∈ Icc 0 L) :
    ∃ u ∈ Icc 0 L, ∀ f : ℝ → Plane, f L = f 0 → ∀ i, observe A (sample P f t) i = glue f f L (finish P S u i) ∧
      observe A (sample P f t) (previous i) = glue f f L (finish P S u i - elapsed P S i) := by
  let v := t - ((1:ℝ)+A.offset) * P.t
  have hd (i) : finish P S v i = t + ((A.sites i).val.val:ℝ)*P.t := by
    rw [finish,A.register]
    unfold v
    push_cast
    ring
  have hlo (i) : 0 ≤ finish P S v i := by
    rw [hd]
    exact add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg _) P.pos.le)
  have hpre : ∃ u ∈ Icc 0 L, ∀ f : ℝ → Plane, f L = f 0 → ∀ i, observe A (sample P f t) i = glue f f L (finish P S u i) := by
    rcases le_or_gt 0 v with hv|hv
    · have h₁ : 0 ≤ ((1:ℝ)+A.offset)*P.t := mul_nonneg (by positivity) P.pos.le
      exact ⟨v,⟨hv,(sub_le_self _ h₁).trans ht.2⟩,fun f _ i => by rw [hd]; rfl⟩
    have hl := hlo (Fin.last S.degree)
    rw [finish_last] at hl
    refine ⟨v+L,⟨hl,by linarith⟩,fun f hf i => ?_⟩
    rw [show finish P S (v+L) i = finish P S v i + L by unfold finish; ring]
    rw [periodic hf ⟨hlo i,by linarith [finish_le (P:=P) v i]⟩,hd]
    rfl
  obtain ⟨u,hu,he⟩ := hpre
  refine ⟨u,hu,fun f hf i => ⟨he f hf i,?_⟩⟩
  specialize he f hf
  cases i using Fin.cases with
  | zero => rw [previous,Fin.cases_zero,he,finish_zero,finish_last,periodic hf hu]
  | succ j => rw [previous,Fin.cases_succ,he,finish_next]



def Traverses (n : ℕ) [NeZero n] (R : Body) (L d : ℝ) (f V : ℝ → Plane) :=
  (∀ t ∈ Icc 0 L, V (t+L) = V t) ∧
    ∀ s t, 0 ≤ s → t ≤ L+L → s < t → t-s ≤ d →
      glue f f L s ∈ interior R.pts → glue f f L t ∈ interior R.pts →
      Segment n (glue f f L s) (glue f f L t) (V s) (V t) (t-s)

lemma Traverses.linked (h : Traverses n R L (P.t+P.t) f V)
    (hf : f L = f 0) (ht : t ∈ Icc 0 L) (A : Synced E S)
    (ho : ∀ i, observe A (sample P f t) i ∈ interior R.pts) :
    Linked P S (observe A (sample P f t)) (observe A (sample P V t)) := by
  obtain ⟨u,hu,he⟩ := unwrap_all A ht
  have hv0 : V L = V 0 := by
    simpa only [zero_add] using h.1 0 ⟨le_rfl,ht.1.trans ht.2⟩
  have hv (s : ℝ) (hs : s ≤ L+L) : glue V V L s = V s := by
    unfold glue
    split
    · rfl
    next hs' =>
      simpa only [sub_add_cancel] using (h.1 (s-L) ⟨by linarith,by linarith⟩).symm
  intro i
  have he₁ := he f hf i
  have he₂ := he V hv0 i
  have hlo := hu.1.trans (start_ge (P:=P) u i)
  have hhi : finish P S u i ≤ L+L := (finish_le u i).trans (by linarith [hu.2])
  have hi := elapsed_pos (P:=P) S i
  rw [he₁.1,he₁.2,he₂.1,he₂.2,hv _ hhi,hv _ (by linarith)]
  have h₁ := ho (previous i)
  have h₂ := ho i
  rw [he₁.2] at h₁
  rw [he₁.1] at h₂
  have hm : elapsed P S i ≤ P.t+P.t := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  simpa only [sub_sub_cancel] using
    h.2 _ _ hlo hhi (sub_lt_self _ hi) (by rwa [sub_sub_cancel]) h₁ h₂

lemma Traverses.span (h : Traverses n R L (P.t+P.t) f V)
    (ha : |a| ≤ P.t) (ht₀ : 0 ≤ t) (ht : t ≤ L+L)
    (hs₀ : 0 ≤ s) (hs : s ≤ L+L) (he : a = s-t)
    (h₁ : glue f f L t ∈ interior R.pts) (h₂ : glue f f L s ∈ interior R.pts) :
    Span n (glue f f L t) (glue f f L s) (V t) a := by
  obtain ⟨ha,hb⟩ := abs_le.mp ha
  subst a
  refine ⟨fun h₀ => ⟨V s,h.2 _ _ ht₀ hs (by linarith) (by linarith [P.pos]) h₁ h₂⟩,?_,?_⟩
  · intro h₀
    rw [neg_sub]
    exact ⟨V s,h.2 _ _ hs₀ ht (by linarith) (by linarith [P.pos]) h₂ h₁⟩
  intro h₀
  rw [sub_eq_zero.mp h₀]

theorem LocalPath.moves (h : LocalPath n R L (P.t+P.t) f) (A : Synced E S) :
    Moves P S (fun t => observe A (sample P f t)) := by
  obtain ⟨hf,V,hv⟩ := h
  change Traverses n R L (P.t+P.t) f V at hv
  intro t ht hi
  refine ⟨observe A (sample P V t),hv.linked hf ht A hi,?_⟩
  intro s hs hj a ha hwr i
  let k := (A.sites i).val
  let b := (k.val:ℝ)*P.t
  have ht₁ := FamilyCurve.sample_time P ht k
  have hs₁ := FamilyCurve.sample_time P hs k
  have hut : t+b ≤ L+L-P.t := ht₁.2
  have hus : s+b ≤ L+L-P.t := hs₁.2
  have hu : b ≤ L-P.t := (by
    have hb : (k.val:ℝ) * P.t ≤ ((P.n:ℝ) * P.t) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) P.pos.le
    unfold b
    linarith [P.duration])
  have hi' : glue f f L (t+b) ∈ interior R.pts := hi i
  have hj' : glue f f L (s+b) ∈ interior R.pts := hj i
  have ht₀ : 0 ≤ t+b := ht₁.1
  have hs₀ : 0 ≤ s+b := hs₁.1
  change Span n (glue f f L (t+b)) (glue f f L (s+b)) (glue V V L (t+b)) a
  have hn : glue V V L (t+b) = V (t+b) := by
    unfold glue
    split
    · rfl
    next h =>
      simpa only [sub_add_cancel] using (hv.1 (t+b-L) ⟨by linarith,by linarith [P.pos]⟩).symm
  rw [hn]
  rcases hwr with he|he|he
  · exact hv.span ha ht₀ (by linarith [P.pos]) hs₀ (by linarith [P.pos]) (by linarith) hi' hj'
  · have hu' : t+b ∈ Icc 0 L := ⟨ht₀,by linarith [hs.2,(abs_le.mp ha).1]⟩
    rw [←periodic hf hu',←hv.1 _ hu']
    exact hv.span ha (by linarith [hu'.1,hu'.2]) (by linarith [hu'.2])
      hs₀ (by linarith [P.pos]) (by linarith) (by rwa [periodic hf hu']) hj'
  have hu' : s+b ∈ Icc 0 L := ⟨hs₀,by linarith [ht.2,(abs_le.mp ha).2]⟩
  rw [←periodic hf hu']
  exact hv.span ha ht₀ (by linarith [P.pos]) (by linarith [hu'.1,hu'.2])
    (by linarith [hu'.2]) (by linarith) hi' (by rwa [periodic hf hu'])

end Stage
end Polygon.Transfer.NormalForm.Sectors
