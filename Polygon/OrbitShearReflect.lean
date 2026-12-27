import Polygon.OrbitShearField

/-! The literal side reflections are involutive isometries. Reversal
of the impact word therefore preserves the length exactly. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Unfolding OrbitMark
variable {n : ℕ} [NeZero n]

lemma mirror (hn : 3 ≤ n) (i : Fin n) (p : Plane) : reflectSide i 0 p =
    point i 0 + (2 * inner ℝ (side i) (p - point i 0)) • side i - (p - point i 0) := by
  rw [reflectSide,movedSide_zero,side_unit hn,one_pow,div_one]

lemma mirror_twice (hn : 3 ≤ n) (i : Fin n) (p : Plane) :
    reflectSide i 0 (reflectSide i 0 p) = p := by
  let v := side i
  let z := point i 0
  have hh : inner ℝ v ((z + (2 * inner ℝ v (p-z)) • v - (p-z)) - z) = inner ℝ v (p-z) := by
    rw [inner_sub_right,inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,show ‖v‖ = 1 from side_unit hn i]
    ring
  rw [mirror hn,mirror hn,hh]
  module

lemma mirror_dist (hn : 3 ≤ n) (i : Fin n) (p q : Plane) :
    dist (reflectSide i 0 p) (reflectSide i 0 q) = dist p q := by
  have he : reflectSide i 0 p - reflectSide i 0 q =
      (2 * inner ℝ (side i) (p-q)) • side i - (p-q) := by
    rw [mirror hn,mirror hn,inner_sub_right,inner_sub_right,inner_sub_right]
    module
  rw [dist_eq_norm,dist_eq_norm,he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_smul,real_inner_smul_left,side_unit hn,Real.norm_eq_abs,
    mul_one,sq_abs]
  ring

def develop : List (Fin n) → Plane → Plane
  | [] => id
  | i :: w => reflectSide i 0 ∘ develop w

lemma develop_append (w v : List (Fin n)) (p : Plane) :
    develop (w ++ v) p = develop w (develop v p) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [develop,ih]

lemma develop_eq (j : Fin n) (w : List (Fin n)) :
    unfolded j w 0 = develop w (point j 0) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [develop,unfolded,ih]

lemma develop_mem (hn : 3 ≤ n) (w : List (Fin n)) {p : Plane} (hp : Point n p) :
    Point n (develop w p) := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact ih.reflect hn i

lemma develop_dist (hn : 3 ≤ n) (w : List (Fin n)) (p q : Plane) :
    dist (develop w p) q = dist p (develop w.reverse q) := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,develop_append]
    change dist (reflectSide i 0 (develop w p)) q =
      dist p (develop w.reverse (reflectSide i 0 q))
    rw [← ih,← mirror_dist hn i (develop w p) (reflectSide i 0 q),mirror_twice hn]

lemma incoming_norm (hn : 3 ≤ n) (p : Leg n) : ‖incoming p‖ = p.length 0 := by
  rw [incoming,Leg.length,← dist_eq_norm,← dist_eq_norm,develop_eq,develop_eq,
    develop_dist hn p.word,dist_comm]

end Polygon.Transfer.Shear
