import Polygon.OrbitRouteLines

/-! # Contact paths and reduction of repeated edge contacts

A contact record gives points in the open sides, in order, with a
bound on the traveled length. It includes zero-time contacts at cuts,
so samples on either side of the same seam can be concatenated.
Cancellation of consecutive equal reflections preserves the whole
development and can only shorten the travel budget. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark
variable {n : ℕ} [NeZero n] {z : space n} {i : Fin n}
    {p a q y : Plane} {w l : List (Fin n)} {s t : ℝ}

inductive Contacts (z : space n) :
    Plane → Plane → List (Fin n) → ℝ → Prop
  | straight {p q : Plane} {t : ℝ} (h : dist p q ≤ t) : Contacts z p q [] t
  | hit {p a q : Plane} {i : Fin n} {w : List (Fin n)} {s t : ℝ}
      (ha : a ∈ edge z i) (hs : dist p a ≤ s) (h : Contacts z a q w t) :
      Contacts z p q (i::w) (s+t)

namespace Contacts

lemma prepend (h : Contacts z a q w t) (hs : dist p a ≤ s) :
    Contacts z p q w (s+t) := by
  cases h with
  | straight ht => exact .straight ((dist_triangle _ _ _).trans (add_le_add hs ht))
  | hit ha ht h =>
    rw [←add_assoc]
    exact .hit ha ((dist_triangle _ _ _).trans (add_le_add hs ht)) h

lemma append (h : Contacts z p a w s) (h' : Contacts z a q l t) :
    Contacts z p q (w ++ l) (s+t) := by
  induction h with
  | straight hs => exact h'.prepend hs
  | hit ha hs _ ih =>
    rw [List.cons_append,add_assoc]
    exact .hit ha hs (ih h')

lemma direct_bound (h : Contacts z p q w t) : dist p q ≤ t := by
  induction h with
  | straight hs => exact hs
  | hit ha hs _ ih => exact (dist_triangle ..).trans (add_le_add hs ih)

lemma side_dist (ha : a ∈ edge z i) (q : Plane) (w : List (Fin n)) :
    dist a (Path.iso z (i::w) q) = dist a (Path.iso z w q) := by
  have hh := (Path.mirrorIso z i).dist_eq a (Path.iso z w q)
  change dist (reflectSide i z a) (reflectSide i z (Path.iso z w q)) = _ at hh
  rw [reflect_fixed ha] at hh
  exact hh

lemma developed_bound (h : Contacts z p q w t) : dist p (Path.iso z w q) ≤ t := by
  induction h with
  | straight hs => exact hs
  | @hit p a q i w s t ha hs h ih =>
    refine (dist_triangle _ a _).trans (add_le_add hs ?_)
    rw [side_dist ha]
    exact ih

def Separate : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | i::j::w => i ≠ j ∧ Separate (j::w)

omit [NeZero n] in
lemma Separate.tail (h : Separate (i::w)) : Separate w := by
  cases w with
  | nil => trivial
  | cons j w => exact h.2

theorem reduce (h : Contacts z p q w t) :
    ∃ l, Contacts z p q l t ∧ Separate l ∧ l.length ≤ w.length ∧
      ∀ y, Path.iso z l y = Path.iso z w y := by
  induction h with
  | straight hs => exact ⟨[],.straight hs,trivial,le_rfl,fun _ => rfl⟩
  | @hit p a q i w s t ha hs h ih =>
    obtain ⟨l,hl,hsep,hlen,he⟩ := ih
    by_cases hh : Separate (i::l)
    · refine ⟨i::l,.hit ha hs hl,hh,by simp [hlen],fun y => ?_⟩
      change reflectSide i z (Path.iso z l y) = reflectSide i z (Path.iso z w y)
      rw [he]
    cases l with
    | nil => exact (hh trivial).elim
    | cons j l =>
      have hij : i = j := by by_contra he;exact hh ⟨he,hsep⟩
      subst j
      cases hl with
      | @hit _ b _ _ _ r u hb hr h' =>
        refine ⟨l,(h'.prepend hr).prepend hs,hsep.tail,?_,fun y => ?_⟩
        · simp only [List.length_cons] at hlen ⊢
          omega
        · change _ = reflectSide i z (Path.iso z w y)
          rw [←he]
          exact (bounce_twice _ _ _).symm

end Contacts
end Polygon.Transfer.Shear.Billiard
