import Polygon.OrbitBandLongitudinal

/-! # Substituting independently constructed trajectories for an auxiliary word -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark
variable {n : ℕ} [NeZero n] {A : Piece n → Prop}

/-- The marked final vertex and the linear part of parallel transport.
No particular spelling of the reflection sequence is imposed. -/
def SameEnd (M L : Leg n) : Prop :=
  M.finish = L.finish ∧ ∀ z, develop M.word z - develop M.word 0 =
    develop L.word z - develop L.word 0

lemma SameEnd.development {M L : Leg n} (he : SameEnd M L)
    (hs : M.start = L.start) (ho : outgoing M = outgoing L) (z : Plane) :
    develop M.word z = develop L.word z := by
  rw [outgoing,outgoing,he.1,hs,sub_left_inj,develop_eq,develop_eq] at ho
  have hh := he.2 (point L.finish 0)
  rw [ho] at hh
  have hz := sub_right_inj.mp hh
  have ht := he.2 z
  rw [hz] at ht
  exact sub_left_inj.mp ht

namespace Label
variable {D : Label n A} {P : ℕ → Leg n}

structure Replacement (D : Label n A) (P : ℕ → Leg n) : Prop where
  start : ∀ a, 0 < a → (P a).start = (D.leg a).start
  out : ∀ a, 0 < a → outgoing (P a) = outgoing (D.leg a)
  terminal : ∀ a, 0 < a → SameEnd (P a) (D.leg a)

namespace Replacement
variable (h : D.Replacement P)

def assign (h : D.Replacement P) : Label n A where
  chord := D.chord
  j := D.j
  b := D.b
  positive := D.positive
  leg := P
  word := D.word
  winding := D.winding
  fits a ha := by
    have he := h.terminal a ha
    have hu := D.fits a ha
    exact ⟨(h.start a ha).trans hu.start,he.1.trans hu.finish,
      fun z => (he.development (h.start a ha) (h.out a ha) z).trans (hu.frames z)⟩
  copy := D.copy
  frame := D.frame

include h

lemma len (a : ℕ) (ha : 0 < a) : h.assign.len a = D.len a :=
  congrArg norm (h.out a ha)

lemma isolated (a : ℕ) (ha : 0 < a) : h.assign.isolated a ↔ D.isolated a := by
  rw [Label.isolated,Label.isolated,h.len a ha]
  rfl

theorem first (hn : 5 ≤ n) (hD : D.First)
    (he : ∀ a, 0 < a → ∀ x : space n, pairing (P a) x = pairing (D.leg a) x) :
    h.assign.First := by
  intro a ha x
  exact same_derivative (by omega) x (h.len a ha) (he a ha x) (hD a ha x)

end Replacement
end Label
end Polygon.Transfer.Shear

