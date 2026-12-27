import Polygon.OrbitHexFrame
import Polygon.OrbitHexPair

/-! # Hexagonal generation from finite geometric and arithmetic data

The same twelve pairs of triangular families serve in all six
degrees. Homogeneous coverage, row identities and modular reduction
are finite algebraic conditions. Only the two estimates on the
actual oscillatory trace are used to pass from geometry to heat.
-/
noncomputable section
namespace Polygon
namespace Hexagon
open Finset Module Wave Transfer Tail OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι] {A : Invariants n ι}

def sample (i : Fin 6) (j : Fin (width i)) : Fin 12 :=
  ⟨j.val,lt_of_lt_of_le j.isLt (show width i ≤ 12 by fin_cases i <;> decide)⟩

def trials : Fin 12 → ℕ := ![45,50,56,69,71,73,84,89,104,111,119,126]

structure Certificate (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι) where
  coeff : Type
  [comm : CommRing coeff]
  reduce : coeff →+* ZMod 10009
  embed : coeff →+* ℂ
  injective : Function.Injective embed
  mat : ∀ i : Fin 6, Matrix (Fin (width i)) (Fin (width i)) coeff
  modular : ∀ i, (mat i).map reduce = matrix (width i) (block i)
  frame : Frame A.presentationMap
  pairs : Fin 12 → Pair n
  cut : ∀ i : Fin 6, Fin (width i) → Cutoff
  bounds : ∀ i j, (pairs (sample i j)).family.Bounds hn hR (cut i j) (i.val+1)
  scale : ∀ i : Fin 6, Fin (width i) → ℝ
  realPart : ∀ i j, frame.reRow i ((mat i).map embed j) =
    scale i j • (pairs (sample i j)).row A (i.val+1)
  imagPart : ∀ i j, frame.imRow i ((mat i).map embed j) = 0

attribute [local instance] Certificate.comm

def HexRows (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι) : Prop :=
  Nonempty (Certificate hn hR A)

set_option maxHeartbeats 1000000 in
theorem HexRows.generation (h : HexRows hn hR A) (ht : n = 6)
    (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) n := by
  obtain ⟨H⟩ := h
  choose index hne hh using H.frame.highest ht A.presentationMap_one
  let pick (L : Dual ℝ (Row ι)) (hL : L ≠ 0) : Σ i, TopPart i :=
    ⟨index L hL, H.frame.value L (index L hL), hne L hL⟩
  refine (congrArg (Generation (S.fullRow A)) ht).mpr
    (.hexagon H.reduce H.embed H.mat H.injective H.modular pick ?_)
  intro L hL hl
  let i := index L hL
  have hd : i.val+1 ≤ n := by omega
  change ((H.mat i).map H.embed).mulVec (H.frame.value L i) = 0
  funext j
  have he := (H.pairs (sample i j)).vanish A _ _ (H.bounds i j) Z S L hd (hh L hL) hl
  rw [Matrix.mulVec,dotProduct,H.frame.pairing,H.realPart,H.imagPart,map_smul,he,smul_zero,map_zero]
  rfl

end Hexagon
end Polygon
