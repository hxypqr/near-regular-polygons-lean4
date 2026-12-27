import Polygon.OrbitShearAtlas

/-! Reflections allow either sign in the coordinate readout and
both positive and negative twists. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Atlas
open Real
variable {n : ℕ} (D : Atlas n)

def Reflects := ∀ {x y : ℝ}, D.has x y → D.has (-x) y

variable {D} {x y : ℝ}

lemma flip_y (hn : 5 ≤ n) (hR : D.Reflects) (h : D.has x y) : D.has x (-y) := by
  have h' := D.rotate (hR h) n
  simpa [rotX, rotY,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] using h'

lemma signs (hn : 5 ≤ n) (hR : D.Reflects) (h : D.has x y)
    {u v : ℝ} (hu : |x| = |u|) (hv : |y| = |v|) : D.has u v := by
  have hh : D.has u y := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = u^2 by rw [← sq_abs x, hu,sq_abs])) with rfl|hh
    · exact h
    · rw [hh] at h
      simpa using hR h
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show y^2 = v^2 by rw [← sq_abs y, hv,sq_abs])) with rfl|hh'
  · exact hh
  · rw [hh'] at hh
    simpa using flip_y hn hR hh

lemma undo_twists (h : D.has x y) (k : ℕ) : D.has x (y-k*Twist.c n*x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    convert D.untwist ih using 1
    push_cast
    ring

lemma twists (hR : D.Reflects) (h : D.has x y) (k : ℕ) :
    D.has x (y+k*Twist.c n*x) := by
  simpa using hR (undo_twists (hR h) k)

def AxisTurn (D : Atlas n) (θ : ℝ) :=
  ∀ {x y : ℝ}, D.has x y → D.has (cos θ*x - sin θ*y) (sin θ*x + cos θ*y)

lemma negative {θ : ℝ} (hR : D.Reflects) (h : D.AxisTurn θ) : D.AxisTurn (-θ) := by
  intro x y hp
  convert hR (h (hR hp)) using 1 <;> rw [cos_neg,sin_neg] <;> ring

lemma tilted (hR : D.Reflects) (chord : Bool) : D.AxisTurn (tilt n chord) := by
  cases chord with
  | true =>
    intro x y h
    simpa [tilt,Twist.angle,rotX,rotY] using D.rotate h 2
  | false =>
    apply negative hR
    intro x y h
    simpa [Twist.angle,rotX,rotY] using D.rotate h 1

lemma to_vertical (hR : D.Reflects) {θ : ℝ} (hθ : D.AxisTurn θ)
    (a : ℝ) (k : ℕ)
    (h : D.has (a*(k*Twist.c n*sin θ^2)) (a*(1-k*Twist.c n*sin θ*cos θ))) :
    D.has 0 a := by
  have h₁ : D.has (a*sin θ) (a*(cos θ-k*Twist.c n*sin θ)) := by
    convert negative hR hθ h using 1
    · rw [cos_neg,sin_neg]
      ring
    · rw [cos_neg,sin_neg]
      linear_combination a*k*Twist.c n*sin θ * sin_sq_add_cos_sq θ
  have h₂ : D.has (a*sin θ) (a*cos θ) := by
    convert twists hR h₁ k using 1
    ring
  convert hθ h₂ using 1
  · ring
  · linear_combination -a * sin_sq_add_cos_sq θ

end Polygon.Transfer.Shear.Axis.Atlas
