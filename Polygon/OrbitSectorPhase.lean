import Polygon.OrbitSectorPartial

/-! # Polar phases and their Cartesian derivatives on the left half-plane -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector.Phase
open Real MeasureTheory Filter Topology Set Strict
open scoped ContDiff

def Q (x : Plane) := x 0 * x 0 + x 1 * x 1
def Y (i : Fin 2) (x : Plane) := if i = 0 then x 1 else 0 - x 0
def A (ν b : ℝ) (x : Plane) := ν/2 * log (Q x) - b * Q x
def B (ν : ℝ) (x : Plane) := ν * (π/2 - arctan (x 1 / x 0))
def C (ν b : ℝ) (x : Plane) := ν / Q x - 2*b
def U (ν b : ℝ) (i : Fin 2) (x : Plane) := C ν b x * x i
def V (ν : ℝ) (i : Fin 2) (x : Plane) := ν * Y i x / Q x
def Z (ν : ℝ) (x : Plane) := 2*ν / Q x ^ 2

variable {x : Plane}

lemma Q_pos (hx : x 0 < 0) : 0 < Q x := by
  unfold Q
  nlinarith [sq_pos_of_neg hx,sq_nonneg (x 1)]

lemma X_deriv (i : Fin 2) : Partial i x (fun z => z i) 1 := by
  simpa using (Partial.coord (x:=x) (i:=i) i)

lemma Y_deriv (i : Fin 2) : Partial i x (Y i) 0 := by
  unfold Y
  fin_cases i
  · simpa using (Partial.coord (x:=x) (i:=0) 1)
  simpa using ((Partial.const (x:=x) (i:=1) 0).sub (Partial.coord 0))

lemma Q_deriv (i : Fin 2) : Partial i x Q (2*x i) := by
  have h₀ := Partial.coord (i:=i) (x:=x) 0
  have h₁ := Partial.coord (i:=i) (x:=x) 1
  apply ((h₀.mul h₀).add (h₁.mul h₁)).change
  fin_cases i <;> simp [two_mul]

lemma A_deriv (hx : x 0 < 0) (ν b : ℝ) (i : Fin 2) :
    Partial i x (A ν b) (U ν b i x) := by
  have hq := Q_deriv (x:=x) i
  apply (((Partial.const (ν/2)).mul (hq.log (Q_pos hx).ne')).sub
    ((Partial.const b).mul hq)).change
  unfold U C
  ring

lemma B_deriv (hx : x 0 < 0) (ν : ℝ) (i : Fin 2) :
    Partial i x (B ν) (V ν i x) := by
  have h₀ := Partial.coord (i:=i) (x:=x) 0
  have h₁ := Partial.coord (i:=i) (x:=x) 1
  apply ((Partial.const ν).mul ((Partial.const (π/2)).sub
    (h₁.div h₀ hx.ne).arctan)).change
  have hp := Q_pos hx
  have he : 1 + (x 1 / x 0)^2 = Q x / x 0 ^ 2 := by
    have := hx.ne
    unfold Q
    field_simp
  rw [he]
  have := hx.ne
  fin_cases i <;> simp [V,Y] <;> field_simp

lemma U_deriv (hx : x 0 < 0) (ν b : ℝ) (i : Fin 2) :
    Partial i x (U ν b i) (C ν b x - Z ν x * (x i)^2) := by
  apply ((((Partial.const ν).div (Q_deriv i) (Q_pos hx).ne').sub
    (Partial.const (2*b))).mul (X_deriv i)).change
  unfold C Z
  ring

lemma V_deriv (hx : x 0 < 0) (ν : ℝ) (i : Fin 2) :
    Partial i x (V ν i) (-Z ν x * x i * Y i x) := by
  apply (((Partial.const ν).mul (Y_deriv i)).div (Q_deriv i) (Q_pos hx).ne').change
  unfold Z
  ring

end CornerRate.Sector.Phase
end Polygon
