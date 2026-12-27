import Polygon.OrbitCylinderSpelling

/-! # No spurious adjacent repetitions in a physical itinerary -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Billiard Transfer.Ray
variable {n : ℕ} [NeZero n] {K : Body} {x : space n} {p v : Plane}

theorem Billiard.Pass.reduced (H : Arena x K) {l : List (Fin n)}
    (h : Pass x p v l) : Spelling.reduced l := by
  induction l generalizing p v with
  | nil => trivial
  | cons i l ih =>
    rw [Pass] at h
    have hr := ih h.2
    cases l with
    | nil => trivial
    | cons j l =>
      refine ⟨?_,hr⟩
      intro he
      subst j
      have h₁ := ((criterion H _ _ _).mpr h.1).1
      have h₂ := ((criterion H _ _ _).mpr h.2.1).1
      rw [H.reflect_face] at h₂
      linarith

namespace Spelling
omit [NeZero n] in
lemma unchanged {l : List (Fin n)} (h : reduced l) : reduce l = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      change Path.push i (reduce (j :: l)) = _
      rw [ih h.2,Path.push,if_neg h.1]

omit [NeZero n] in
theorem clean_fixed (w : List (Fin n)) : reduce (Path.clean w) = Path.clean w :=
  unchanged (reduced_reduce w)

theorem fixed (H : Arena x K) {L : Leg n} (h : Through L x) : trim L = L := by
  have hh : Pass x (point L.start x) (move x L.word (point L.finish x) - point L.start x)
      L.word := pass_iff.mpr h
  have hw := unchanged (hh.reduced H)
  cases L
  simp only [trim] at *
  congr

/-- All representatives giving the same reduced word lead to just one
test on the moving chart. -/
theorem test_iff (H : Arena x K) (L : Leg n) :
    Through (trim L) x ↔ ∃ M : Leg n, Through M x ∧ trim L = trim M := by
  constructor
  · intro h
    exact ⟨_,h,(fixed H h).symm⟩
  · rintro ⟨M,h,e⟩
    rw [e,fixed H h]
    exact h

end Spelling
end Polygon.Transfer.Shear
