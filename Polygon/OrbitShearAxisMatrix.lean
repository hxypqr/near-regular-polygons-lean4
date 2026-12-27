import Polygon.OrbitShearRecovery

/-! The two coordinate axes of a positive word are interchanged by
reversing middle chord indices. Every merged block has determinant one. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Unfolding Compression

variable {n : ℕ}

lemma cassini (hn : 5 ≤ n) (j : ℕ) :
    u n (j+1) * u n (j+1) - u n j * u n (j+2) = 1 := by
  apply Subtype.ext
  simp only [Subfield.coe_sub, Subfield.coe_mul, Subfield.coe_one, u_val hn]
  induction j with
  | zero =>
    simp [chord, (Unfolding.sin_pos (n := n) (by omega)).ne']
  | succ j ih =>
    change chord (π/n) (j+2) * chord (π/n) (j+2) -
      chord (π/n) (j+1) * chord (π/n) (j+1+2) = 1
    rw [chord_succ _ (j+1)]
    rw [chord_succ _ j] at ih ⊢
    linear_combination ih

lemma unit_block (hn : 5 ≤ n) (b : Block n) : b.matrix.det = 1 := by
  rw [Matrix.det_fin_two]
  cases b with
  | shear i t => fin_cases i <;> simp [Block.matrix]
  | middle j lo hi =>
    simpa [Block.matrix, mul_comm] using cassini hn j

lemma unit_develop (hn : 5 ≤ n) (l : List (Block n)) :
    (Compression.develop l).det = 1 := by
  induction l with
  | nil => simp [Compression.develop]
  | cons b l ih =>
    change (b.matrix * Compression.develop l).det = _
    rw [Matrix.det_mul, unit_block hn, ih, mul_one]

def flip (hn : 5 ≤ n) : Block n → Block n
  | .shear i t => .shear (1-i) t
  | .middle j hj hhi => .middle (n-(j+2)) (by omega) (by omega)

lemma flip_block (hn : 5 ≤ n) (b : Block n) (i j : Fin 2) :
    (flip hn b).matrix i j = b.matrix (1-i) (1-j) := by
  cases b with
  | shear r t =>
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [flip, Block.matrix]
  | middle k lo hi =>
    fin_cases i <;> fin_cases j <;>
      simp [Block.matrix, flip] <;>
      exact (congrArg (u n) (by omega)).trans (Compression.reflect hn (by omega))

lemma flip_develop (hn : 5 ≤ n) (l : List (Block n)) (i j : Fin 2) :
    Compression.develop (l.map (flip hn)) i j = Compression.develop l (1-i) (1-j) := by
  induction l generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> simp [Compression.develop]
  | cons b l ih =>
    change ((flip hn b).matrix * Compression.develop (l.map (flip hn))) i j =
      (b.matrix * Compression.develop l) (1-i) (1-j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, flip_block, ih, sub_zero, sub_self]
    exact add_comm _ _

def orient (hn : 5 ≤ n) (r : Fin 2) (l : List (Block n)) :=
  if r = 0 then l else l.map (flip hn)

lemma orient_det (hn : 5 ≤ n) (r : Fin 2) (l : List (Block n)) :
    let M := Compression.develop (orient hn r l)
    (M 0 0).val * (M 1 1).val - (M 1 0).val * (M 0 1).val = 1 := by
  intro M
  have h : M.det = 1 := unit_develop hn _
  rw [Matrix.det_fin_two, mul_comm (M 0 1)] at h
  exact congrArg Subtype.val h

end Polygon.Transfer.Shear.Axis
