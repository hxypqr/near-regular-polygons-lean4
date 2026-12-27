import Polygon.OrbitCylinderRecovery

/-! # Canceling adjacent wall repetitions in a moving unfolding -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Filter Topology

namespace Spelling
variable {n : ℕ}

abbrev push (i : Fin n) := Path.push i
abbrev reduce (w : List (Fin n)) := Path.clean w

def reduced : List (Fin n) → Prop
  | [] | [_] => True
  | i :: j :: l => i ≠ j ∧ reduced (j::l)

lemma reduced_push (i : Fin n) {l : List (Fin n)} (h : reduced l) :
    reduced (push i l) := by
  cases l with
  | nil => trivial
  | cons j l =>
    rw [push,Path.push]
    split
    · cases l with
      | nil => trivial
      | cons => exact h.2
    · exact ⟨by assumption,h⟩

theorem reduced_reduce (l : List (Fin n)) : reduced (reduce l) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact reduced_push i ih

lemma push_twice (i : Fin n) {l : List (Fin n)} (h : reduced l) :
    push i (push i l) = l := by
  cases l with
  | nil => simp [push,Path.push]
  | cons j l =>
    rw [push,Path.push]
    split
    next he =>
      subst j
      cases l with
      | nil => rfl
      | cons k l => exact if_neg h.1
    next => simp [Path.push]

theorem delete_pair (l r : List (Fin n)) (i : Fin n) :
    reduce (l ++ i :: i :: r) = reduce (l ++ r) := by
  induction l with
  | nil => exact push_twice i (reduced_reduce r)
  | cons j l ih => exact congrArg (Path.push j) ih

variable [NeZero n]

lemma move_push (x : space n) (z : Plane) (i : Fin n) (l : List (Fin n)) :
    move x (push i l) z = reflectSide i x (move x l z) := by
  cases l with
  | nil => rfl
  | cons j l =>
    rw [push,Path.push]
    split
    next he => subst j;exact (bounce_twice _ _ _).symm
    next => rfl

theorem move_reduce (x : space n) (l : List (Fin n)) (z : Plane) :
    move x (reduce l) z = move x l z := by
  induction l with
  | nil => rfl
  | cons i l ih => change move x (push i (reduce l)) z = _;rw [move_push,ih];rfl

theorem end_reduce (x : space n) (l : List (Fin n)) (i : Fin n) :
    unfolded i (reduce l) x = unfolded i l x := by
  rw [moved_endpoint,moved_endpoint,move_reduce]

theorem develop_reduce (l : List (Fin n)) (z : Plane) :
    develop (reduce l) z = develop l z := by
  have he (w : List (Fin n)) : develop w z = move 0 w z := by
    induction w with
    | nil => rfl
    | cons i l ih => simp [develop,move,ih]
  rw [he,he,move_reduce]

def trim (L : Leg n) : Leg n :=
  ⟨L.start,L.finish,reduce L.word,by rw [end_reduce]; exact L.nonzero⟩

theorem length (L : Leg n) (x : space n) : (trim L).length x = L.length x := by
  simp only [Leg.length,trim,end_reduce]

end Spelling
end Polygon.Transfer.Shear
