import Polygon.OrbitShearAxisPositive

/-! The actual frame polynomial obtained by projecting the displacement
parallel and perpendicular to the transported twist axis. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
local notation "dev" => Compression.develop
variable {n : ℕ}

/-- In an oblique frame the Gram matrix has diagonal one and
off-diagonal cos θ. The perpendicular projection uses the area form. -/
lemma gram (a b x y θ : ℝ) :
    (a^2+2*cos θ*a*b+b^2) * (x^2+2*cos θ*x*y+y^2) =
      (sin θ * (a*y-b*x))^2 + ((a+b*cos θ)*x+(b+a*cos θ)*y)^2 := by
  linear_combination -(a*y-b*x)^2 * sin_sq_add_cos_sq θ

structure View (n : ℕ) where
  axis : List (Block n)
  X : ℝ
  Y : ℝ

namespace View
variable (D : View n)

def a := (dev D.axis 0 0).val
def b := (dev D.axis 1 0).val
def c := (dev D.axis 0 1).val
def d := (dev D.axis 1 1).val
def N := (direction D.axis).val
def x (t : ℝ) := D.a*(D.X+t*(2*cos (π/n))*D.Y) + D.c*D.Y
def y (t : ℝ) := D.b*(D.X+t*(2*cos (π/n))*D.Y) + D.d*D.Y
def dot (t : ℝ) :=
  (D.a+D.b*cos (π/n))*D.x t + (D.b+D.a*cos (π/n))*D.y t

lemma det (hn : 5 ≤ n) : D.a*D.d-D.b*D.c = 1 := by
  have h := unit_develop hn D.axis
  rw [Matrix.det_fin_two, mul_comm (dev D.axis 0 1)] at h
  exact congrArg Subtype.val h

lemma form (hn : 5 ≤ n) :
    D.N = D.a^2 + 2*cos (π/n)*D.a*D.b + D.b^2 := by
  rw [N, direction, Q_val, u_two hn]
  rfl

lemma area (hn : 5 ≤ n) (t : ℝ) : D.a*D.y t-D.b*D.x t = D.Y := by
  unfold x y
  linear_combination D.Y * D.det hn

lemma energy (hn : 5 ≤ n) (t : ℝ) :
    D.N*(D.x t^2 + 2*cos (π/n)*D.x t*D.y t + D.y t^2) =
      (sin (π/n)*D.Y)^2 + (D.dot t)^2 := by
  rw [D.form hn, gram, D.area hn]
  rfl

lemma dot_eq (hn : 5 ≤ n) (t : ℝ) :
    D.dot t = D.dot 0 + t*(2*cos (π/n))*D.Y*D.N := by
  rw [D.form hn]
  unfold dot x y
  ring

def run (hn : 5 ≤ n) (hne : n ≠ 6) (hy : 0 < D.Y) : Run n where
  x := sin (π/n)*D.Y / √D.N
  y := D.dot 0 / √D.N
  z := D.N
  x_ne := div_ne_zero (mul_ne_zero (Unfolding.sin_pos (by omega)).ne' hy.ne')
    (sqrt_pos.mpr (norm_pos hn hne D.axis)).ne'
  z_ne := (norm_pos hn hne D.axis).ne'
  axis := D.axis
  norm := (abs_of_pos (norm_pos hn hne D.axis)).symm

variable {U : Target n}

lemma vertical (hn : 5 ≤ n) (hne : n ≠ 6) (hy : 0 < D.Y)
    (hu : U.c = Twist.c n) (t : ℝ) :
    (D.run hn hne hy).vert U t = D.dot t / √D.N := by
  have hs : sin (π/n) ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
  have hn' : 0 < D.N := norm_pos hn hne D.axis
  rw [D.dot_eq hn]
  simp only [Run.vert, Run.v, run, hu, Twist.c, Twist.angle, cot_eq_cos_div_sin]
  field_simp

lemma polynomial (hn : 5 ≤ n) (hne : n ≠ 6) (hy : 0 < D.Y)
    (hu : U.c = Twist.c n) (t : ℝ) :
    (D.run hn hne hy).P U t = D.x t^2 + 2*cos (π/n)*D.x t*D.y t + D.y t^2 := by
  have hn' : 0 < D.N := norm_pos hn hne D.axis
  rw [Run.P, D.vertical hn hne hy hu]
  change (sin (π/n)*D.Y / √D.N)^2 + _ = _
  rw [div_pow, div_pow, sq_sqrt hn'.le, ← add_div, ← D.energy hn, mul_div_cancel_left₀ _ hn'.ne']

lemma aligned (hn : 5 ≤ n) (hne : n ≠ 6) (hy : 0 < D.Y)
    (hu : U.c = Twist.c n) {k t : ℝ} (h : (D.run hn hne hy).Aligned U k t) :
    |sin (π/n)*D.y t| = |U.x| ∧ |D.x t + cos (π/n)*D.y t| = |U.vert k| := by
  obtain ⟨ha,hb,_,hp,hq⟩ := h
  have ha' : D.a = 1 := congrArg Subtype.val ha
  have hb' : D.b = 0 := congrArg Subtype.val hb
  have ht := D.area hn t
  have hn' : D.N = 1 := by simp [D.form hn, ha', hb']
  simp only [ha', hb', one_mul, zero_mul, sub_zero] at ht
  rw [D.vertical hn hne hy hu] at hq
  constructor
  · simpa [run, hn', ht] using hp
  · simpa [dot, hn', ha', hb'] using hq

end View
end Polygon.Transfer.Shear.Axis
