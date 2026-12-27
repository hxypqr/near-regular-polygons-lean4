import Polygon.OrbitHexCyclotomic
import Polygon.OrbitHexCoverage

/-! # A finite test for the hexagonal blocks

One complex coefficient and its proposed residue are checked at
each matrix entry. No lift or specialization is supplied as input.
A degree block only needs to cover the coordinate rows of that degree.
-/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete
open Real Module OrbitMark OrbitFactor Transfer

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

def Compatible (i : Fin 6) (j k : Fin (width i)) (z : ℂ) : Prop :=
  (z,matrix (width i) (block i) j k) ∈ Special.clear both

theorem from_entries (ht : n = 6)
    (m : ∀ i, Matrix (Fin (width i)) (Fin (width i)) ℂ)
    (hm : ∀ i j k, Compatible i j k (m i j k))
    (d : ι → ℕ) (hd : Grading A d) (u v : ∀ i, Fin (width i) → Row ι)
    (h : ∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈
      Submodule.span ℝ (Set.range (u i) ∪ Set.range (v i)))
    (pairs : Fin 12 → Pair n)
    (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (pairs (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hh : ∀ i, (pairs i).Honeycomb (trials i))
    (hr : ∀ i j, (∑ k, ((m i j k).re • u i k - (m i j k).im • v i k)) =
      (pairs (sample i j)).normalizedRow A (trials (sample i j)) (i.val+1))
    (hi : ∀ i j, (∑ k, ((m i j k).re • v i k + (m i j k).im • u i k)) = 0) :
    HexRows hn hR A := by
  let M (i : Fin 6) : Matrix (Fin (width i)) (Fin (width i)) Coeff :=
    Matrix.of fun j k => ⟨(m i j k,matrix (width i) (block i) j k),hm i j k⟩
  refine certificate ht M (fun i => ?_) (graded_frame A d hd u v h) pairs cut hb hh ?_ ?_
  · ext j k
    rfl
  · exact hr
  · exact hi

end Hexagon.Concrete
end Polygon
