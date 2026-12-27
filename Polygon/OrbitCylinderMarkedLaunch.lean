import Polygon.OrbitBandRateBasis
import Polygon.OrbitCylinderIdentify

/-! # Genuine labels from the terminal tile and a finite row of first variations -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Axis Billiard Core
variable {n : ℕ} [NeZero n] {K : Body} {A : Piece n → Prop}

namespace Label
variable (D : Label n A)

/-- These data can be read from the actual sequence of impacted walls.
Only the scalar first variations on a basis need to be compared. -/
def Marked (K : Body) : Prop :=
  ∀ a, 0 < a → ∀ M, D.Starts K a M →
    M.finish = stop D.chord D.j ∧
    Tile.terminal M.word = Tile.target D.chord D.j ∧
    rates M = rates (D.leg a)

def shot (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K) (a : ℕ) : Leg n :=
  if ha : 0 < a then (D.actual H hn hK ha).choose else D.leg a

lemma shot_spec (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K) {a : ℕ} (ha : 0 < a) :
    D.Starts K a (D.shot H hn hK a) := by
  rw [shot,dif_pos ha]
  exact (D.actual H hn hK ha).choose_spec.1

namespace Marked
variable {D} (h : D.Marked K) (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K)
include h

theorem replace : D.Replacement (D.shot H hn hK) where
  start _ ha := (D.shot_spec H hn hK ha).2.1
  out _ ha := (D.shot_spec H hn hK ha).out hn hK ha
  terminal a ha := by
    obtain ⟨he,ht,-⟩ := h a ha _ (D.shot_spec H hn hK ha)
    exact Tile.marks hn ha he ht

theorem first (hD : D.First) : (h.replace H hn hK).assign.First := by
  apply (h.replace H hn hK).first hn hD
  intro a ha
  exact (rates_iff (by omega) _ _).mp (h a ha _ (D.shot_spec H hn hK ha)).2.2

theorem trajectory {a : ℕ} (ha : 0 < a) :
    Trajectory K ((h.replace H hn hK).assign.leg a) 0 :=
  (D.shot_spec H hn hK ha).1

end Marked
end Label
end Polygon.Transfer.Shear

