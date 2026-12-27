import Polygon.OrbitShearPathSpell

/-! Cancelling immediate returns preserves the moving development.
The negative initial tile for a side is inserted before cancellation. -/
noncomputable section
namespace Polygon.Transfer.Shear.Path
open OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

def push (i : Fin n) : List (Fin n) → List (Fin n)
  | [] => [i]
  | j :: l => if i = j then l else i :: j :: l

def clean : List (Fin n) → List (Fin n)
  | [] => []
  | i :: l => push i (clean l)

omit [NeZero n] in
lemma reduced (l : List (Fin n)) : (clean l).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [clean]
  | cons i l ih =>
    rw [clean]
    cases he : clean l with
    | nil => simp [push]
    | cons j a =>
      rw [he] at ih
      by_cases hij : i = j
      · simpa [push,hij] using ih.tail
      · simpa only [push,if_neg hij,List.isChain_cons_cons] using And.intro hij ih

lemma iso_push (x : space n) (i : Fin n) (l : List (Fin n)) :
    iso x (push i l) = mirrorIso x i * iso x l := by
  cases l with
  | nil => rfl
  | cons j l =>
    by_cases hij : i = j
    · rw [push,if_pos hij,hij,iso,← mul_assoc]
      have h : mirrorIso x j * mirrorIso x j = 1 := by
        ext p : 1
        exact bounce_twice _ _ _
      rw [h,one_mul]
    · rw [push,if_neg hij,iso]

lemma cleaned (x : space n) (l : List (Fin n)) : iso x (clean l) = iso x l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [clean,iso_push,ih,iso]

def sheet (chord : Bool) (j : Fin n) (x : space n) : Plane ≃ᵢ Plane :=
  if chord then 1 else mirrorIso x j

lemma sheet_fixes (chord : Bool) (j : Fin n) (x : space n) :
    sheet chord j x (point j x) = point j x := by
  cases chord with
  | true => rfl
  | false =>
    change reflectSide j x (point j x) = _
    simp [reflectSide]

lemma sheet_base (chord : Bool) (j : Fin n) (p : Plane) :
    sheet chord j 0 p = fold chord j p := by cases chord <;> rfl

def sideWord (R : Reader n) (W : Word ↥(space n)) (chord : Bool) (j : Fin n) (a b : ℕ) :=
  let w := spell R (a,b) W
  clean (if chord then w else j :: w)

lemma read (R : Reader n) (W : Word ↥(space n)) (chord : Bool) (j : Fin n)
    (a b : ℕ) (x : space n) :
    iso x (sideWord R W chord j a b) = sheet chord j x * iso x (spell R (a,b) W) := by
  unfold sideWord
  rw [cleaned]
  cases chord <;> simp [sheet,iso]

end Polygon.Transfer.Shear.Path
