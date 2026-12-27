import Polygon.OrbitEdge

/-! # First-order developed isometries and nested twisting words

A segment has a translation at the regular polygon. Its shape derivative
is the sum of a rotation and a translation. Composition includes the
term obtained by rotating the second translation. Integer powers have
a quadratic formula, also for negative winding numbers.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Module

variable {V : Type} [AddCommGroup V] [Module ℝ V]

@[ext]
structure Segment (V : Type) [AddCommGroup V] [Module ℝ V] where
  v : Plane
  α : Dual ℝ V
  w : V →ₗ[ℝ] Plane

namespace Segment

instance : One (Segment V) := ⟨⟨0,0,0⟩⟩

instance : Mul (Segment V) := ⟨fun A B =>
  ⟨A.v + B.v,A.α + B.α,A.w + B.w + A.α.smulRight (J B.v)⟩⟩

theorem mul_v (A B : Segment V) : (A*B).v = A.v + B.v := rfl
theorem mul_α (A B : Segment V) (x : V) : (A*B).α x = A.α x + B.α x := rfl
theorem mul_w (A B : Segment V) (x : V) :
    (A*B).w x = A.w x + B.w x + A.α x • J B.v := rfl

/-- Action on the position and first variation of a moving endpoint. -/
def move (A : Segment V) (x : V) (p : Plane × Plane) : Plane × Plane :=
  (p.1 + A.v,p.2 + A.α x • J p.1 + A.w x)

theorem move_mul (A B : Segment V) (x : V) (p : Plane × Plane) :
    (A*B).move x p = A.move x (B.move x p) := by
  simp only [move,mul_v,mul_α,mul_w,map_add,Prod.mk.injEq]
  constructor <;> module

def power (A : Segment V) (r : ℝ) : Segment V :=
  ⟨r • A.v,r • A.α,r • A.w + (r*(r-1)/2) • A.α.smulRight (J A.v)⟩

theorem power_v (A : Segment V) (r : ℝ) : (A.power r).v = r • A.v := rfl
theorem power_α (A : Segment V) (r : ℝ) (x : V) : (A.power r).α x = r * A.α x := rfl
theorem power_w (A : Segment V) (r : ℝ) (x : V) :
    (A.power r).w x = r • A.w x + (r*(r-1)/2) • (A.α x • J A.v) := rfl

theorem power_zero (A : Segment V) : A.power 0 = 1 := by
  simp [power]
  rfl

theorem power_one (A : Segment V) : A.power 1 = A := by simp [power]

theorem power_add (A : Segment V) (r t : ℝ) : A.power (r+t) = A.power r * A.power t := by
  refine Segment.ext ?_ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · rw [mul_v,power_v,power_v,power_v,add_smul]
  · simp only [mul_α,power_α,add_mul]
  · simp only [mul_w,power_w,power_α,power_v,map_smul]
    module

instance : Inv (Segment V) := ⟨fun A => A.power (-1)⟩

instance : Group (Segment V) := Group.ofLeftAxioms
  (fun A B C => by
    refine Segment.ext ?_ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    · simp only [mul_v,add_assoc]
    · simp only [mul_α,add_assoc]
    · simp only [mul_w,mul_α,mul_v,map_add];module)
  (fun A => by
    refine Segment.ext ?_ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    · exact zero_add _
    · exact zero_add _
    · change 0 + A.w x + (0:ℝ) • J A.v = A.w x
      simp)
  (fun A => by
    change A.power (-1)*A = 1
    exact (congrArg (A.power (-1) * ·) A.power_one.symm).trans
      (by rw [← power_add,neg_add_cancel,power_zero]))

theorem power_int (A : Segment V) (k : ℤ) : A.power k = A^k := by
  induction k using Int.inductionOn' (b:=0) with
  | zero => rw [Int.cast_zero,power_zero,zpow_zero]
  | succ k _ ih => rw [Int.cast_add,Int.cast_one,power_add,power_one,ih,zpow_add_one]
  | pred k _ ih => rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg,power_add,ih,zpow_sub_one];rfl

end Segment

def count (m : ℤ × ℤ) : Dual ℝ (ℝ × ℝ) :=
  (m.1:ℝ) • LinearMap.fst ℝ ℝ ℝ + (m.2:ℝ) • LinearMap.snd ℝ ℝ ℝ

theorem count_int (m z : ℤ × ℤ) :
    count m (z.1,z.2) = ((m.1*z.1 + m.2*z.2 : ℤ):ℝ) := by
  simp [count]

/-- Each repeated block can itself contain powered loops. -/
inductive Word (V : Type) [AddCommGroup V] [Module ℝ V]
  | fixed : Segment V → Word V
  | join : Word V → Word V → Word V
  | loops : ℤ × ℤ → Word V → Word V

namespace Word

def eval (z : ℝ × ℝ) : Word V → Segment V
  | fixed A => A
  | join A B => eval z A * eval z B
  | loops m A => (eval z A).power (count m z)

def wind (z : ℤ × ℤ) : Word V → Segment V
  | fixed A => A
  | join A B => wind z A * wind z B
  | loops m A => (wind z A)^(m.1*z.1 + m.2*z.2)

theorem eval_wind (A : Word V) (z : ℤ × ℤ) :
    A.eval (z.1,z.2) = A.wind z := by
  induction A with
  | fixed => rfl
  | join A B ha hb => rw [eval,wind,ha,hb]
  | loops m A ha => rw [eval,wind,ha,count_int,Segment.power_int]

end Word
end Closing
end OrbitMark
end Polygon
