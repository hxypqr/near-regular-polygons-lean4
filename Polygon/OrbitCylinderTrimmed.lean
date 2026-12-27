import Polygon.OrbitCylinderSpelling

/-! # The reduced label carries the same motion at every winding -/
noncomputable section
namespace Polygon.Transfer.Shear
open Filter Topology OrbitMark Spelling Billiard
variable {n m : ℕ} [NeZero n] {A : Piece n → Prop}

def Label.trimmed (D : Label n A) : Label n A where
  chord := D.chord
  j := D.j
  b := D.b
  positive := D.positive
  leg a := trim (D.leg a)
  word := D.word
  winding := D.winding
  fits a ha := by
    have h := D.fits a ha
    refine ⟨h.start,h.finish,fun z => ?_⟩
    exact (develop_reduce _ _).trans (h.frames z)
  copy := D.copy
  frame := D.frame

namespace Label
variable (D : Label n A)

def trimmedMotion (H : D.Motion) : D.trimmed.Motion where
  transitions := H.transitions
  frames := H.frames
  marked a ha x := by
    filter_upwards [H.marked a ha x] with s hs
    obtain ⟨g,hg,he⟩ := hs
    exact ⟨g,hg,(end_reduce _ _ _).trans he⟩

lemma trimmed_len (a : ℕ) : D.trimmed.len a = D.len a := Spelling.length _ _

lemma trimmed_isolated (a : ℕ) : D.trimmed.isolated a ↔ D.isolated a := by
  rw [isolated,isolated,trimmed_len]
  rfl

theorem trimmed_first (H : D.Motion) (hn : 5 ≤ n) {a : ℕ} (ha : 0 < a) (x : space n) :
    HasDerivAt (fun s : ℝ => (D.trimmed.leg a).length (s • x))
      (D.form (D.angleAt a) x) 0 := (D.trimmedMotion H).first hn ha x

end Label
end Polygon.Transfer.Shear

