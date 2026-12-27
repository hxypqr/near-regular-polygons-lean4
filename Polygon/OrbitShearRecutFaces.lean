import Polygon.OrbitShearRecutRooms

/-! # Affine support tests for vertical chords and inclined walls -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Room
open Real Billiard
variable {n : ℕ} [NeZero n] {F : Room} {K : Body}
    {u v w A B t r : ℝ}

lemma face_eval (F : Room) (i : Fin n) (u v : ℝ) :
    face 0 i (F.locate u v) = face 0 i F.o + u*face 0 i F.X + v*face 0 i F.Y := by
  rw [locate,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma chord_mem (H : Arena (0 : OrbitMark.space n) K)
    (h : ∀ v, |v| = A → F.locate t v ∈ K.pts) (hu : |u| ≤ A) :
    F.locate t u ∈ K.pts := by
  have ha := (abs_nonneg _).trans hu
  apply (H.inside _).mpr
  intro i
  rw [face_eval]
  rcases le_total 0 (face 0 i F.Y) with hi|hi
  · have he := (H.inside _).mp (h A (abs_of_nonneg ha)) i
    rw [face_eval] at he
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hu).2 hi]
  · have he := (H.inside _).mp (h (-A) (by rw [abs_neg,abs_of_nonneg ha])) i
    rw [face_eval] at he
    linarith [mul_le_mul_of_nonpos_right (abs_le.mp hu).1 hi]

lemma chord_saturated (H : Arena (0 : OrbitMark.space n) K)
    (h : ∀ v, |v| = A → F.locate t v ∈ K.pts) (hu : |u| < A)
    {i : Fin n} (he : face 0 i (F.locate t u) = 1) : face 0 i F.Y = 0 := by
  have ha := (abs_nonneg _).trans hu.le
  rw [face_eval] at he
  rcases lt_trichotomy 0 (face 0 i F.Y) with hi|hi|hi
  · have hl := (H.inside _).mp (h A (abs_of_nonneg ha)) i
    rw [face_eval] at hl
    linarith [mul_lt_mul_of_pos_right (abs_lt.mp hu).2 hi]
  · exact hi.symm
  · have hl := (H.inside _).mp (h (-A) (by rw [abs_neg,abs_of_nonneg ha])) i
    rw [face_eval] at hl
    linarith [mul_lt_mul_of_neg_right (abs_lt.mp hu).1 hi]

lemma interpolate (F : Room) (w u v r : ℝ) :
    F.locate (r*w) ((1-r)*u+r*v) = (1-r) • F.locate 0 u + r • F.locate w v := by
  unfold locate
  module

lemma wall_endpoints (F : Room) (n j : ℕ) (a : Bool) (s r : ℝ) :
    F.wall n j a s r = (1-r) • F.locate 0 (s*half n j a) +
      r • F.locate (width n j) (s*half n j (!a)) := by
  rw [← interpolate,wall]
  congr 1
  ring

lemma shared_face (H : Arena (0 : OrbitMark.space n) K)
    {p q : Plane} (hp : p ∈ K.pts) (hq : q ∈ K.pts)
    (hr : 0 < r) (hr' : r < 1) {i : Fin n}
    (he : face 0 i ((1-r) • p + r • q) = 1) : face 0 i p = 1 ∧ face 0 i q = 1 := by
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have ha := (H.inside _).mp hp i
  have hb := (H.inside _).mp hq i
  constructor
  · apply ha.eq_of_not_lt
    intro hh
    nlinarith
  · apply hb.eq_of_not_lt
    intro hh
    nlinarith

end Polygon.Transfer.Shear.Axis.Strips.Room

