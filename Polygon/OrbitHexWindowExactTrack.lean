import Polygon.OrbitHexWindowExactPhysical
import Polygon.OrbitShearRaySymmetry

/-! # A finite-period crossing test for the explicit Eisenstein words

Both developed endpoints are reflected at each step. Their determinant
signs decide if that step meets the open side from the interior. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Crossing
open Real OrbitMark Physical Transfer Transfer.Shear.Billiard

def Follow (p q : Plane) (w : Word) := Pass 0 p (q-p) w

lemma follow_cons (p q : Plane) (i : Label) (w : Word) :
    Follow p q (i::w) ↔ signs 0 p (q-p) i ∧ Follow (fire i p) (fire i q) w := by
  rw [Follow,Follow,Pass,reflect_sub]
  rfl

lemma determinant (a b c d : ℝ) :
    Polygon.Selection.wedge (lat a b) (lat c d) = (a*d-b*c)*(√3/2) := by
  simp [lat,Polygon.Selection.wedge]
  ring

lemma left_negative (a b c d : ℝ) :
    Polygon.Selection.wedge (lat a b) (lat c d) < 0 ↔ a*d-b*c < 0 := by
  rw [determinant,←neg_pos,←neg_mul,mul_pos_iff_of_pos_right (by positivity),neg_pos]

lemma right_positive (a b c d : ℝ) :
    0 < Polygon.Selection.wedge (lat a b) (lat c d) ↔ 0 < a*d-b*c := by
  rw [determinant,mul_pos_iff_of_pos_right (by positivity)]

def Track (p q : Plane) (w : Word) (p' q' : Plane) :=
  ∀ tail : Word, Follow p' q' tail → Follow p q (w ++ tail)

variable {p q p' q' p'' q'' : Plane} {w u : Word}

lemma Track.append (h : Track p q w p' q') (h' : Track p' q' u p'' q'') :
    Track p q (w++u) p'' q'' := by
  intro tail ht
  rw [List.append_assoc]
  exact h _ (h' _ ht)

lemma Track.follow (h : Track p q w p' q') : Follow p q w := by
  simpa only [List.append_nil] using h [] (by simp [Follow,Pass])

lemma repeat_run (P Q : ℕ → Plane) (w : Word) (a k : ℕ)
    (h : ∀ i, a ≤ i → i < a+k → Track (P i) (Q i) w (P (i+1)) (Q (i+1))) :
    Track (P a) (Q a) (repeatW w k) (P (a+k)) (Q (a+k)) := by
  induction k generalizing a with
  | zero => exact fun _ ht => ht
  | succ k ih =>
    rw [repeatW,show a+k.succ = a+1+k by omega]
    exact (h a le_rfl (by omega)).append (ih (a+1) (fun i hi hi' => h i (by omega) (by omega)))

lemma tail_run (P Q : ℕ → Plane) (w : Word) (a : ℕ) (ha : 0 < a)
    (h : Track p q w.tail (P 1) (Q 1))
    (h' : ∀ i, 1 ≤ i → i < a → Track (P i) (Q i) w (P (i+1)) (Q (i+1)))
    (hw : w ≠ []) :
    Track p q (repeatW w a).tail (P a) (Q a) := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  subst a
  have ht := repeat_run P Q w 1 b (fun i hi hi' => h' i hi (by omega))
  rw [show 1+b = b.succ by omega] at ht
  have he : (w ++ repeatW w b).tail = w.tail ++ repeatW w b := by
    cases w with
    | nil => contradiction
    | cons i w => rfl
  rw [repeatW,he]
  exact h.append ht

end Polygon.Hexagon.Packet.Crossing

