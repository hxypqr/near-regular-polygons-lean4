import Polygon.OrbitShearRayLeg

/-! A non-recursive version of the sign criterion. Each collision
can be checked separately using the two endpoints developed up to
that wall, without computing any preceding hit times. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {K : Body} {x : space n} {p q : Plane}
  {w : List (Fin n)}

def Across (x : space n) (p q : Plane) (i : Fin n) :=
  signs x p (reflectSide i x q - p) i

def Cuts (x : space n) (p q : Plane) (w : List (Fin n)) :=
  ∀ (a : List (Fin n)) (i : Fin n) (b : List (Fin n)), w = a ++ i :: b →
    Across x (move x a.reverse p) (move x b q) i

lemma move_append (x : space n) (a b : List (Fin n)) (p : Plane) :
    move x (a ++ b) p = move x a (move x b p) := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [move,ih]

lemma cuts_cons (i : Fin n) :
    Cuts x p q (i :: w) ↔ Across x p (move x w q) i ∧ Cuts x (reflectSide i x p) q w := by
  constructor
  · intro h
    refine ⟨h [] i w rfl,?_⟩
    intro a j b he
    have hh := h (i::a) j b (by simp [he])
    rw [List.reverse_cons,move_append] at hh
    exact hh
  · rintro ⟨hi,ht⟩ a j b he
    cases a with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hi
    | cons k a =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,hb⟩ := he
      rw [List.reverse_cons,move_append]
      exact ht _ _ _ hb

lemma reflect_sub (x : space n) (i : Fin n) (p q : Plane) :
    reflect x i (q-p) = reflectSide i x q - reflectSide i x p := by
  have h := reflect_line i x p (q-p) 1
  simp only [line,one_smul,add_sub_cancel] at h
  rw [h]
  abel

lemma pass_iff : Pass x p (move x w q-p) w ↔ Cuts x p q w := by
  induction w generalizing p with
  | nil =>
    refine ⟨fun _ a i b he => ?_,fun _ => trivial⟩
    have hh := congrArg List.length he
    simp at hh
  | cons i w ih =>
    rw [Pass,cuts_cons,reflect_sub]
    have he : reflectSide i x (move x (i :: w) q) = move x w q := bounce_twice _ _ _
    rw [he,ih]
    rfl

def Through (L : Leg n) (x : space n) :=
  Cuts x (point L.start x) (point L.finish x) L.word

theorem physical (H : Arena x K) (L : Leg n) (he : L.word ≠ []) :
    Trajectory K L x ↔ Through L x := by
  rw [test H,Accepts,velocity,moved_endpoint,pass_iff,Through]
  exact and_iff_left (fun h => False.elim (he h))

end Polygon.Transfer.Shear.Billiard
