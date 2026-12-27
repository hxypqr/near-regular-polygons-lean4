import Polygon.OrbitArmInterceptFrame
import Polygon.OrbitShearCoreLetters

/-! # Centering a core loop in the fixed prefix frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

def center (i : Fin n) (h : ℕ) := turn (-(h*Twist.angle n)) (OrbitMark.side i)

def Centered (e : Plane) (p : List (Fin n)) (i : Fin n) (h : ℕ) : Prop :=
  frame p (center i h) = e

lemma center_up (hn : 5 ≤ n) (i : Fin n) (h : ℕ) :
    center (i+1) (h+2) = center i h := by
  rw [center,center,Shear.side_next hn,turn_comp]
  push_cast
  congr 1
  ring

lemma center_mirror (hn : 5 ≤ n) (i : Fin n) (h : ℕ) :
    frame [i] (center (i+(h:Fin n)) h) = center i h := by
  have hh : frame [i] (OrbitMark.side i) = OrbitMark.side i := by
    rw [frame_cons,show frame ([] : List (Fin n)) (OrbitMark.side i) = OrbitMark.side i from rfl,
      Core.flip_side,neg_neg]
  rw [center,center,side_n hn,turn_comp,frame_turn,hh,show parity [i] = -1 by simp [parity]]
  congr 1
  ring

lemma Centered.up (H : Centered e p i h) (hn : 5 ≤ n) : Centered e p (i+1) (h+2) := by
  rw [Centered,center_up hn]
  exact H

lemma Centered.down (hn : 5 ≤ n) (H : Centered e p i (h+2)) :
    Centered e p (i-1) h := by
  rw [Centered,← center_up hn,sub_add_cancel]
  exact H

lemma Centered.forward (H : Centered e p i h) (hn : 5 ≤ n) :
    Centered e (p ++ [i]) (i+(h:Fin n)) h := by
  rw [Centered,frame_append,center_mirror hn]
  exact H

lemma Centered.backward (H : Centered e p i h) (hn : 5 ≤ n) :
    Centered e (p ++ [i-(h:Fin n)]) (i-(h:Fin n)) h := by
  let k := i - (h:Fin n)
  have he : frame [k] (center i h) = center k h := by
    simpa only [show k+(h:Fin n)=i by unfold k;abel] using center_mirror hn k h
  have hf (v : Plane) : frame [k] (frame [k] v) = v := by
    change -Core.flip k (-Core.flip k v) = v
    rw [map_neg,neg_neg,Core.flip_flip,show k+k-k-k=0 by abel,Core.shift_zero]
  change frame (p ++ [k]) (center k h) = e
  rw [frame_append,← he,hf]
  exact H

theorem center_normal (hn : 5 ≤ n) (i : Fin n) (h : ℕ) :
    Core.normal i - Core.normal (i-((h+1:ℕ):Fin n)) =
      circumference n h • center i (h+1) := by
  let k := i - ((h+1:ℕ):Fin n)
  have hk : k+((h+1:ℕ):Fin n) = i := sub_add_cancel _ _
  have hs := span hn k (h+1)
  rw [hk] at hs
  have hc : circumference n h = 2*cos (Twist.angle n) * Unfolding.chord (Twist.angle n) (h+1) := by
    rw [circumference,Unfolding.chord_succ,Twist.angle]
    ring
  have he := side_n hn k (h+1)
  rw [hk] at he
  rw [hs,hc,center,he,turn_comp]
  congr 2
  ring

end Polygon.Transfer.Shear.Core.Arms
