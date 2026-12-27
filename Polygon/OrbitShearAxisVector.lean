import Polygon.OrbitShearAxisRun

/-! Reading off the two oblique components from a run at any position
in the reduced word. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
local notation "dev" => Compression.develop
variable {n : ℕ}

/-- Columns are ordered with the selected axis first. -/
def vector (s : ℝ) (l : List (Block n)) (i : Fin 2) :=
  s * (dev l i 0).val

def view (hn : 5 ≤ n) (s : ℝ) (a l : List (Block n)) (r : Fin 2) : View n :=
  ⟨orient hn r a, vector s l r, vector s l (1-r)⟩

lemma component (hn : 5 ≤ n) (s : ℝ) (a l : List (Block n)) (r i : Fin 2)
    (t : ℕ) :
    vector s (a ++ .shear r t :: l) i =
      (dev a i r).val * (vector s l r + ((t+1:ℕ):ℝ)*(2*cos (π/n))*vector s l (1-r)) +
        (dev a i (1-r)).val * vector s l (1-r) := by
  have h : dev (a ++ .shear r t :: l) = dev a * ((Block.shear r t).matrix * dev l) :=
    by simp [Compression.develop]
  unfold vector
  rw [h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Block.matrix, Matrix.of_apply, Subfield.coe_add,
    Subfield.coe_mul]
  fin_cases r <;> simp [u_two hn] <;> ring

lemma first (hn : 5 ≤ n) (s : ℝ) (a l : List (Block n)) (r : Fin 2) (t : ℕ) :
    (view hn s a l r).x (t+1:ℕ) = vector s (a ++ .shear r t :: l) r := by
  rw [component hn]
  fin_cases r <;> simp [View.x, View.a, View.c, view, orient, flip_develop]

lemma second (hn : 5 ≤ n) (s : ℝ) (a l : List (Block n)) (r : Fin 2) (t : ℕ) :
    (view hn s a l r).y (t+1:ℕ) = vector s (a ++ .shear r t :: l) (1-r) := by
  rw [component hn]
  fin_cases r <;> simp [View.y, View.b, View.d, view, orient, flip_develop]

lemma square (hn : 5 ≤ n) (w : Compression.Chain n) (r : Fin 2) :
    let v := vector w.scalar.val w.blocks
    w.square.val = v r ^ 2 + 2*cos (π/n) * v r * v (1-r) + v (1-r)^2 := by
  intro v
  have h : (w.scalar^2).val = w.scalar.val^2 := map_pow (Unfolding.ground n).subtype _ _
  rw [Compression.Chain.square, Subfield.coe_mul, h, direction, Q_val, u_two hn]
  fin_cases r <;> simp [v, vector] <;> ring

end Polygon.Transfer.Shear.Axis
