import Polygon.OrbitShearPathFold

/-! The endpoints and winding data determine an actual nonzero
unfolding for each exponent. In particular the frame identity
and both terminal directions require no extra input. -/
noncomputable section
namespace Polygon.Transfer.Shear.Path
open Real OrbitMark OrbitMark.Closing
variable {n b : ℕ} [NeZero n] {R : Reader n} {W : Word ↥(space n)}
  {chord : Bool} {j : Fin n}

lemma frames (hn : 5 ≤ n) (h : literal R W) (chord : Bool) (j : Fin n)
    (a b : ℕ) (p : Plane) :
    develop (sideWord R W chord j a b) p = fold chord j (p + (W.wind (a,b)).v) := by
  rw [← iso_base,read]
  change sheet chord j 0 (iso 0 _ p) = _
  rw [sheet_base,iso_base,develop_eq (by omega) h]

lemma nonzero (hn : 5 ≤ n) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W)
    (a : ℕ) :
    unfolded (stop chord j) (sideWord R W chord j a b) 0 ≠ point j 0 := by
  intro he
  have hv := hw.eval hn a b
  have ha := W.eval_wind (a,b)
  simp only [Int.cast_natCast] at ha
  rw [ha] at hv
  rw [Shear.develop_eq,frames hn h,point_zero,point_zero] at he
  have ht := fold_dist hn chord j (vertex n (stop chord j) + (W.wind (a,b)).v) (vertex n j)
  rw [he,fold_vertex hn,dist_self,dist_eq_norm,hv] at ht
  have hs := vector_square hn chord j a b
  rw [← ht] at hs
  nlinarith [sq_pos_of_pos (x_pos hn hb chord),sq_nonneg (outerY n chord a b)]

def leg (hn : 5 ≤ n) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W) (a : ℕ) :
    Leg n :=
  ⟨j,stop chord j,sideWord R W chord j a b,nonzero hn hb h hw a⟩

lemma fits (hn : 5 ≤ n) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W) (a : ℕ) :
    Fits chord j W a b (leg hn hb h hw a) := ⟨rfl,rfl,frames hn h chord j a b⟩

lemma no_repeat (hn : 5 ≤ n) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W) (a : ℕ) :
    (leg hn hb h hw a).word.IsChain (· ≠ ·) := reduced _

end Polygon.Transfer.Shear.Path
