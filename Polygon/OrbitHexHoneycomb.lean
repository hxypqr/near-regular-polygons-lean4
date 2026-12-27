import Polygon.OrbitHexRows
import Polygon.OrbitHexSample
import Polygon.OrbitHexWeight

/-! # The normalized hexagonal moments used by the modular certificate

The input concerns just the two representatives, in cyclic order.
Projection absorbs both dihedral orbits and the trace weights reduce
to the two algebraic numbers w and w'. -/
noncomputable section
namespace Polygon
namespace Hexagon
open Real Transfer Finset Module OrbitMark OrbitFactor Wave

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

def w₁ (b : ℕ) := weight (X 17) (X 24) (Y b) (1-Y b)
def w₂ (b : ℕ) := weight (X 17) (X 24) (1-Y b) (Y b)

namespace Pair
variable (P : Pair n)

def rep (o : Bool) := P.family.circuits (P.order.symm (o,0))

structure Honeycomb (b : ℕ) : Prop where
  first : Angles (P.rep true) (X 17) (X 24) (Y b) (1-Y b)
  second : Angles (P.rep false) (X 17) (X 24) (1-Y b) (Y b)
  ordinary_eq : ordinary (P.rep true) = ordinary (P.rep false)

def normalizedRow (A : Invariants n ι) (b d : ℕ) :=
  w₁ b • A.presentationMap.project (power d (P.ξ true)) +
  w₂ b • A.presentationMap.project (power d (P.ξ false))

theorem normalizedRow_eq (A : Invariants n ι) (hn : n = 6) (b d : ℕ) (h : P.Honeycomb b) :
    P.normalizedRow A b d = (w₁ b / P.w true) • P.row A d := by
  have h₁ : P.w true ≠ 0 := (P.rep true).W_ne (by omega)
  have h₂ : P.w true * w₂ b = P.w false * w₁ b :=
    ratio h.first h.second hn (by ring) h.ordinary_eq two_large
  have he : w₁ b / P.w true * P.w false = w₂ b := by
    field_simp
    linarith
  rw [normalizedRow,row,component,component,smul_add,smul_smul,smul_smul,he,div_mul_cancel₀ _ h₁]

end Pair

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

theorem of_honeycomb (ht : n = 6) {K : Type} [CommRing K]
    (reduce : K →+* ZMod 10009) (embed : K →+* ℂ) (hinj : Function.Injective embed)
    (mat : ∀ i : Fin 6, Matrix (Fin (width i)) (Fin (width i)) K)
    (hm : ∀ i, (mat i).map reduce = matrix (width i) (block i))
    (frame : Frame A.presentationMap) (pairs : Fin 12 → Pair n)
    (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (pairs (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hh : ∀ i, (pairs i).Honeycomb (trials i))
    (hr : ∀ i j, frame.reRow i ((mat i).map embed j) =
      (pairs (sample i j)).normalizedRow A (trials (sample i j)) (i.val+1))
    (hi : ∀ i j, frame.imRow i ((mat i).map embed j) = 0) :
    HexRows hn hR A := by
  refine ⟨{
    coeff := K
    reduce := reduce
    embed := embed
    injective := hinj
    mat := mat
    modular := hm
    frame := frame
    pairs := pairs
    cut := cut
    bounds := hb
    scale := fun i j => w₁ (trials (sample i j)) / (pairs (sample i j)).w true
    realPart := ?_
    imagPart := hi }⟩
  exact fun i j => (hr i j).trans ((pairs _).normalizedRow_eq A ht _ _ (hh _))

end Hexagon
end Polygon
