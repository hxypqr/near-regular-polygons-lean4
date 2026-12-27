import Polygon.OrbitCylinderActual
import Polygon.OrbitCylinderCleanRecovery

/-! # It suffices to identify the list of walls, without either endpoint -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Axis Billiard Spelling
variable {n a : ℕ} [NeZero n] {K : Body} {A : Piece n → Prop}

namespace Label
variable {L : Label n A} {M : Leg n}

theorem Starts.out (h : L.Starts K a M) (hn : 5 ≤ n) (hK : Regular n K)
    (ha : 0 < a) : outgoing M = outgoing (L.leg a) := by
  have hr : bearing (L.leg a) = departure n L.chord (L.angleAt a) :=
    ((L.fits a ha).angles hn ha L.positive L.winding).1
  rw [launch_vector hn hK h.1,h.2.2.2,h.2.1,h.2.2.1,hr]
  exact ((L.fits a ha).rays hn ha L.positive L.winding).1.symm

theorem Starts.equal_trim (h : L.Starts K a M) (hn : 5 ≤ n) (hK : Regular n K)
    (ha : 0 < a) (hw : M.word = reduce (L.leg a).word) : M = trim (L.leg a) := by
  have he := h.out hn hK ha
  have hs := h.2.1
  rw [outgoing,outgoing,hs,sub_left_inj,hw,moved_endpoint,moved_endpoint,move_reduce] at he
  have hf : M.finish = (L.leg a).finish := (regular (by omega) hK).injective
    (move_injective 0 _ he)
  generalize L.leg a = P at hs hf hw ⊢
  cases P
  cases M
  simp only at hs hf hw
  unfold Spelling.trim
  congr

theorem Starts.iff_word (h : L.Starts K a M) (hn : 5 ≤ n) (hK : Regular n K)
    (ha : 0 < a) : Through (trim (L.leg a)) 0 ↔ M.word = reduce (L.leg a).word := by
  have hr := regular (by omega) hK
  constructor
  · intro ht
    have hp : Trajectory K (trim (L.leg a)) 0 :=
      (L.trimmed.physical hn hK ha).mpr ht
    have hv : velocity M 0 = velocity (trim (L.leg a)) 0 := by
      change outgoing M = outgoing (trim (L.leg a))
      rw [h.out hn hK ha]
      change outgoing (L.leg a) = unfolded (L.leg a).finish (reduce (L.leg a).word) 0 - _
      rw [end_reduce]; rfl
    have he := Billiard.unique hr ((test hr _).mp h.1) ((test hr _).mp hp) h.2.1 hv
    exact congrArg Leg.word he
  · intro hw
    rw [← h.equal_trim hn hK ha hw]
    exact (Billiard.physical hr _ (L.reflects hn ha h.2.2.2)).mp h.1

end Label
end Polygon.Transfer.Shear
