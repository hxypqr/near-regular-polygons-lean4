import Polygon.OrbitShearTransport
import Polygon.OrbitShearForce

/-! Read the actual reflection word in the marked frames. A side
starts on the opposite sheet. It is enough to identify the forward
developing isometry to also recover the terminal ray. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing
variable {n a b : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module ℝ V]
variable {chord : Bool} {j : Fin n} {W : Word V} {p : Leg n}

def fold (chord : Bool) (j : Fin n) (z : Plane) :=
  if chord then z else reflectSide j 0 z

lemma fold_vertex (hn : 5 ≤ n) (chord : Bool) (j : Fin n) :
    fold chord j (vertex n j) = vertex n j := by
  simp [fold,mirror (by omega : 3 ≤ n),point_zero]

lemma fold_dist (hn : 5 ≤ n) (chord : Bool) (j : Fin n) (z w : Plane) :
    dist (fold chord j z) (fold chord j w) = dist z w := by
  cases chord with
  | true => rfl
  | false => exact mirror_dist (by omega) _ _ _

lemma fold_dot (hn : 5 ≤ n) (chord : Bool) (j : Fin n) (z : Plane) :
    inner ℝ (side j) (fold chord j z - vertex n j) = inner ℝ (side j) (z - vertex n j) := by
  cases chord with
  | true => rfl
  | false =>
    change inner ℝ (side j) (reflectSide j 0 z - vertex n j) = _
    rw [mirror (by omega),point_zero,inner_sub_right,inner_sub_right,
      inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,side_unit (by omega)]
    ring

structure Fits (chord : Bool) (j : Fin n) (W : Word V) (a b : ℕ) (p : Leg n) : Prop where
  start : p.start = j
  finish : p.finish = stop chord j
  frames : ∀ z, develop p.word z = fold chord j (z + (W.wind (a,b)).v)

lemma Fits.out (hn : 5 ≤ n) (hw : Wind chord j W) (h : Fits chord j W a b p) :
    outgoing p = fold chord j (vector chord j a b + vertex n j) - vertex n j := by
  have he := hw.eval hn a b
  have hh := W.eval_wind (a,b)
  simp only [Int.cast_natCast] at hh
  rw [outgoing,develop_eq,h.frames,point_zero,point_zero,h.start,h.finish,← hh,← he,
    sub_add_cancel]

lemma Fits.back (hn : 5 ≤ n) (hw : Wind chord j W) (h : Fits chord j W a b p) :
    incoming p = -vector chord j a b := by
  have hh := W.eval_wind (a,b)
  simp only [Int.cast_natCast] at hh
  have he : develop p.word.reverse (vertex n j) = vertex n j - (W.eval (a,b)).v := by
    apply dist_eq_zero.mp
    rw [dist_comm,← develop_dist (by omega),h.frames,← hh,sub_add_cancel,fold_vertex hn,
      dist_self]
  rw [incoming,develop_eq,point_zero,point_zero,h.start,h.finish,he,← hw.eval hn]
  abel

lemma Fits.dot (hn : 5 ≤ n) (hw : Wind chord j W) (h : Fits chord j W a b p) :
    inner ℝ (side p.start) (outgoing p) = inner ℝ (side j) (vector chord j a b) := by
  rw [h.start,h.out hn hw,fold_dot hn,add_sub_cancel_right]

theorem Fits.square (hn : 5 ≤ n) (hw : Wind chord j W) (h : Fits chord j W a b p) :
    p.length 0 ^ 2 = X n chord b ^ 2 + outerY n chord a b ^ 2 := by
  rw [← incoming_norm (by omega),h.back hn hw,norm_neg,vector_square hn]

theorem Fits.arithmetic (hn : 5 ≤ n) (hw : Wind chord j W) (h : Fits chord j W a b p)
    {U : Compression.Target n} (hu : Matches chord b U) :
    p.length 0 ^ 2 = U.P (↑(2*n*a : ℕ)) := by
  rw [h.square hn hw,hu.value]

end Polygon.Transfer.Shear
