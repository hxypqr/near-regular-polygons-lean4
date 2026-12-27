import Polygon.OrbitShearRecutVerticalJoin

/-! # The two physical cylinder decompositions and the resulting fold

All rooms here are made from vertices of the given regular polygon.
The sole remaining interface for the canonical atlas is in the opposite
direction: read off a sequence of complete strips from the flights. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open RegularTiles Billiard
variable {n : ℕ} [NeZero n] {K : Body}

def tiling (hn : 5 ≤ n) (hK : Regular n K) : Tiling n K where
  has := RegularTiles.Has n
  exists_room hj a := available hj a
  initial h hu := by
    obtain ⟨i,hi⟩ := h.first hn hu
    exact ⟨i,hi,h.aligned hn i⟩
  final h hv := h.last hn hv
  left h hu := h.left_mem hn (regular (by omega) hK) hu
  right h hv := h.right_mem hn (regular (by omega) hK) hv
  across h hu hv ht := h.across hn (regular (by omega) hK) hu hv ht
  adjacent h hs := h.adjacent hn (regular (by omega) hK) hs
  joins h hs := hs.joins hn (regular (by omega) hK) h

theorem folds (hn : 5 ≤ n) (hK : Regular n K) : Folds n K :=
  ((tiling hn hK).charts hn hK).folds hn hK

theorem canonical_leg (hn : 5 ≤ n) (hK : Regular n K) (h : Reads n K)
    {L : Leg n} (ht : Trajectory K L 0) : (canonical hn).available (Piece.single L) :=
  trajectory hn hK h (folds hn hK) ht

theorem canonical_piece (hn : 5 ≤ n) (hK : Regular n K) (h : Reads n K)
    {P : Piece n} (ht : ∀ L ∈ P.start :: P.rest, L.word = [] ∨ Trajectory K L 0) :
    (canonical hn).available P :=
  physical hn hK h (folds hn hK) ht

end Polygon.Transfer.Shear.Axis.Strips

