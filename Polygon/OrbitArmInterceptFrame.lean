import Polygon.OrbitArmIntercept
import Polygon.OrbitArmInterceptParameters

/-! # The linear action and parity of an unfolded prefix -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n : ℕ}

def parity (s : List (Fin n)) : ℝ := (-1 : ℝ)^s.length

lemma parity_sign (s : List (Fin n)) : parity s = 1 ∨ parity s = -1 := by
  induction s with
  | nil => simp [parity]
  | cons i s ih =>
    rcases ih with h|h <;> simp only [parity,List.length_cons,pow_succ] at * <;>
      simp [h]

lemma parity_snoc (s : List (Fin n)) (i : Fin n) :
    parity (s ++ [i]) = -parity s := by simp [parity,pow_succ]

variable [NeZero n]

def frame : List (Fin n) → Plane →ₗ[ℝ] Plane
  | [] => LinearMap.id
  | i :: w => (- (flip i).toLinearEquiv.toLinearMap).comp (frame w)

lemma frame_cons (i : Fin n) (s : List (Fin n)) (v : Plane) :
    frame (i :: s) v = -flip i (frame s v) := rfl

lemma frame_append (s t : List (Fin n)) (v : Plane) :
    frame (s ++ t) v = frame s (frame t v) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.cons_append,frame_cons,ih,frame_cons]

lemma frame_side (s : List (Fin n)) (i : Fin n) :
    frame (s ++ [i]) (OrbitMark.side i) = frame s (OrbitMark.side i) := by
  rw [frame_append,frame_cons,show frame ([] : List (Fin n)) (OrbitMark.side i) =
      OrbitMark.side i from rfl,flip_side,neg_neg]

lemma frame_diff (hn : 5 ≤ n) (s : List (Fin n)) (x y : Plane) :
    develop s x - develop s y = frame s (x-y) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [develop,Function.comp_apply,beam_sub,beam_base hn,ih,frame_cons]

lemma frame_turn (s : List (Fin n)) (t : ℝ) (v : Plane) :
    frame s (turn t v) = turn (parity s * t) (frame s v) := by
  induction s with
  | nil => simp [frame,parity]
  | cons i s ih =>
    have he : parity (i::s) = -parity s := by simp [parity,pow_succ]
    rw [frame_cons,ih,he,neg_mul,frame_cons]
    simp only [turn,rot_apply,map_add,map_smul,flip_J,map_neg,cos_neg,sin_neg]
    module

def mid (i : Fin n) := (1/2:ℝ) • normal i

lemma mid_fixed (hn : 5 ≤ n) (i : Fin n) : reflectSide i 0 (mid i) = mid i := by
  rw [mirror_eq hn,mid,map_smul,flip_normal,show i+i-i = i by abel]
  module

lemma mid_step (hn : 5 ≤ n) (s : List (Fin n)) (i : Fin n) (d : ℕ) :
    develop (s ++ [i]) (mid (i+(d:Fin n))) - develop s (mid i) =
      (C n * w n d) •
        turn (-parity s * (d*Twist.angle n)) (frame s (OrbitMark.side i)) := by
  have hh : develop (s ++ [i]) (mid i) = develop s (mid i) := by
    rw [develop_append]
    exact congrArg (develop s) (mid_fixed hn i)
  rw [← hh,frame_diff hn,mid,mid,← smul_sub,span hn,map_smul,map_smul,
    frame_turn,parity_snoc,frame_side,smul_smul]
  congr 1
  rw [Unfolding.chord,C,w,cot_eq_cos_div_sin]
  ring

end Polygon.Transfer.Shear.Core.Arms
