import Polygon.OrbitShearTargets

/-! Development of cylinder windings. A transverse crossing records
the two bounding chord lengths, the degree of its cylinder lift and
the signed number of turns made by one twist. The sign convention is
positive from left to right in the upward frame. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def width (n j : ℕ) := sin (((j:ℝ)+1)*(π/n))
def circumference (n j : ℕ) :=
  Unfolding.chord (π/n) j + Unfolding.chord (π/n) (j+2)

lemma cylinder (n j : ℕ) : circumference n j = Twist.c n * width n j := by
  let t := π/n
  have h₁ : (j:ℝ)*t = ((j:ℝ)+1)*t - t := by ring
  have h₂ : ((j:ℝ)+2)*t = ((j:ℝ)+1)*t + t := by ring
  unfold circumference Unfolding.chord Twist.c Twist.angle width
  push_cast
  rw [h₁,h₂,sin_sub,sin_add,cot_eq_cos_div_sin]
  ring

/-- Record of a single crossing of the lifted cylinder between the
chords of spans j and j+2. -/
structure Crossing (n : ℕ) where
  j : ℕ
  valid : j+2 ≤ n
  degree : ℕ
  divides : degree ∣ n
  right : Bool
  number : ℤ
  winds : number*degree = (if right then 1 else -1)*(2*(n:ℤ))

def Crossing.shift (c : Crossing n) : ℝ :=
  (if c.right then 1 else -1) * width n c.j
def Crossing.distance (c : Crossing n) : ℝ :=
  c.degree * circumference n c.j

lemma Crossing.advance (c : Crossing n) :
    c.number * c.distance = scale n * c.shift := by
  have h := congrArg (fun k : ℤ => (k:ℝ)) c.winds
  simp only [Int.cast_mul,Int.cast_natCast,apply_ite Int.cast,Int.cast_one,Int.cast_neg,
    Int.cast_ofNat] at h
  rw [distance,cylinder,← mul_assoc,h,shift]
  unfold Closing.scale Twist.c Twist.angle
  ring

/-- In coordinates with e upward, the horizontal axis is −Je. -/
def transverse (e p : Plane) := inner ℝ (-J e) p

/-- The number of crossings is fixed. Winding counts vary with
the exponent a, and are measured in the lifted cylinders. -/
inductive Outer (n : ℕ) (e : Plane) : Word V → ℝ → Prop
  | fixed (A : Segment V) : Outer n e (.fixed A) 0
  | pass (c : Crossing n) (A : Segment V) (h : A.v = c.distance • e) :
    Outer n e (.loops (c.number,0) (.fixed A)) c.shift
  | join {U W : Word V} {r s : ℝ} (hu : Outer n e U r) (hw : Outer n e W s) :
    Outer n e (.join U W) (r+s)

variable {e f : Plane} {U W : Word V} {r s : ℝ}

lemma Outer.displacement (h : Outer n e W r) (a b : ℝ) :
    (W.eval (a,b)).v = (W.eval (0,0)).v + (scale n*a*r) • e := by
  induction h with
  | fixed => simp [Word.eval]
  | pass c A ha =>
    simp only [Word.eval,Segment.power_v,count,LinearMap.smul_apply,
      LinearMap.fst_apply,Int.cast_zero,zero_smul,add_zero,smul_eq_mul,
      mul_zero,zero_mul,zero_add,ha,smul_smul]
    rw [show (c.number:ℝ)*a*c.distance = scale n*a*c.shift by
      rw [mul_right_comm,c.advance];ring]
  | join hu hw ihu ihw =>
    rw [Word.eval,Word.eval,Segment.mul_v,Segment.mul_v,ihu,ihw]
    module

/-- Fixed parts undergo only the outer twist. A complete inner core
is first twisted by the outer shear, then repeated with the negative
inner winding number. The two real indices record the signed widths
crossed by the original path in each of the two decompositions. -/
inductive Nested (n : ℕ) (e f : Plane) : Word V → ℝ → ℝ → Prop
  | base {U : Word V} {s : ℝ} (h : Outer n e U s) : Nested n e f U s 0
  | inner (c : Crossing n) {U : Word V}
      (h : Outer n e U (transverse e (c.distance • f)))
      (hd : (U.eval (0,0)).v = c.distance • f) :
    Nested n e f (.loops (0,-c.number) U) 0 c.shift
  | join {U W : Word V} {r s t u : ℝ}
      (hu : Nested n e f U r s) (hw : Nested n e f W t u) :
    Nested n e f (.join U W) (r+t) (s+u)

lemma Nested.displacement (h : Nested n e f W r s) (a b : ℝ) :
    (W.eval (a,b)).v = (W.eval (0,0)).v + (scale n*a*r) • e -
      (scale n*b*s) • (f + (scale n*a*transverse e f) • e) := by
  induction h with
  | base hu => simp [hu.displacement a b]
  | inner c ho hd =>
    simp only [Word.eval,Segment.power_v,count,LinearMap.smul_apply,
      LinearMap.snd_apply,Int.cast_zero,Int.cast_neg,zero_smul,
      smul_eq_mul,mul_zero,zero_add,ho.displacement a b,hd]
    rw [show transverse e (c.distance • f) = c.distance * transverse e f by
      rw [transverse,transverse,real_inner_smul_right]]
    rw [show scale n*b*c.shift = (c.number:ℝ)*c.distance*b by rw [c.advance];ring]
    module
  | join hu hw ihu ihw =>
    rw [Word.eval,Word.eval,Segment.mul_v,Segment.mul_v,ihu,ihw]
    module

end Polygon.Transfer.Shear
