import Polygon.OrbitShearRaySign

/-! A finite sign check determines the order on the whole straight
development. Time is not reset in the test. In the physical route
each intermediate time is positive and the total time is prescribed. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}
  {p v q : Plane} {t : ℝ} {w : List (Fin n)}

def Pass (x : space n) : Plane → Plane → List (Fin n) → Prop
  | _, _, [] => True
  | p, v, i :: l => signs x p v i ∧ Pass x (reflectSide i x p) (reflect x i v) l

lemma Pass.shift (h : Pass x p v w) (s : ℝ) : Pass x (line p v s) v w := by
  have hd (p v y : Plane) :
      Polygon.Selection.wedge v (y-line p v s) = Polygon.Selection.wedge v (y-p) := by
    simp [Polygon.Selection.wedge,line]
    ring
  induction w generalizing p v with
  | nil => trivial
  | cons i w ih =>
    rw [Pass,reflect_line]
    exact ⟨by simpa only [signs,hd] using h.1,ih h.2⟩

inductive Trip (x : space n) (K : Body) (q : Plane) : Plane → Plane → ℝ → List (Fin n) → Prop
  | stop {p v : Plane} {t : ℝ} (hf : Flight K p v t)
      (he : line p v t = q) (hq : q ∈ K.pts.extremePoints ℝ) :
      Trip x K q p v t []
  | step {p v : Plane} {t s : ℝ} {i : Fin n} {l : List (Fin n)} (hf : Flight K p v s)
      (he : line p v s ∈ edge x i)
      (tail : Trip x K q (line p v s) (reflect x i v) (t-s) l) :
      Trip x K q p v t (i :: l)

lemma Trip.pos (h : Trip x K q p v t w) : 0 < t := by
  induction h with
  | stop hf _ _ => exact hf.pos
  | step hf _ _ ih => linarith [hf.pos]

lemma Trip.realized (h : Trip x K q p v t w) (H : Arena x K) :
    Realized H.table p v w := by
  induction h with
  | stop hf he hq => exact .stop hf (he.symm ▸ hq)
  | step hf he _ ih => exact .step hf he ih

lemma trip_of_pass (H : Arena x K) (hq : q ∈ K.pts.extremePoints ℝ)
    (hb : q ∈ frontier K.pts) (hi : Entry x K p v q t w) (hw : Pass x p v w)
    (he : move x w q = line p v t) : Trip x K q p v t w := by
  induction w generalizing p v t with
  | nil =>
    change q = line p v t at he
    exact .stop (H.finish hi he.symm hq hb) he.symm hq
  | cons i w ih =>
    obtain ⟨hv,s,hs⟩ := (criterion H p v i).mpr hw.1
    refine .step (H.hit hi hv hs) hs (ih (.inr ⟨i,hs,?_⟩) ?_ ?_)
    · rw [H.reflect_face]
      exact neg_neg_of_pos hv
    · have ht := hw.2.shift s
      rw [← reflect_line,reflect_fixed hs] at ht
      exact ht
    · rw [← reflect_shift x hs,← he]
      exact (bounce_twice _ _ _).symm

lemma Trip.pass (h : Trip x K q p v t w) (H : Arena x K) : Pass x p v w := by
  induction h with
  | stop => trivial
  | @step p v t s i l hf he _ ih =>
    refine ⟨(criterion H p v i).mp ⟨?_,s,he⟩,?_⟩
    · have hh := H.hit_eq he
      have hh' := (H.strict _).mp (hf.inside (s/2) ⟨by linarith [hf.pos],by linarith [hf.pos]⟩) i
      rw [line,map_add,map_smul,smul_eq_mul] at hh hh'
      exact pos_of_mul_pos_right (by linarith : 0 < s * face x i v) hf.pos.le
    · have hs := ih.shift (-s)
      have hp : line p v 0 = p := by simp [line]
      rw [show -s = 0-s by ring,← reflect_shift x he,hp] at hs
      exact hs

end Polygon.Transfer.Shear.Billiard
