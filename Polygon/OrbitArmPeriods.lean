import Polygon.OrbitArmRealized
import Polygon.OrbitArmPairs

/-! # Period decomposition for the actual lists in the moving chart -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

omit [NeZero n] in
lemma repeated (B : ℕ → List (Fin n)) (H : Periodic B) (b : ℕ) :
    blocks B (2*n*b) = copies (blocks B n) (2*b) := by
  rw [show 2*n*b = n*(2*b) by ring,blocks_period H]

lemma unclipped (m t : ℕ) (ht : 0 < t) :
    ∃ v : List (Fin n), blocks (sideBlock m) t = 0 :: v := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [blocks_succ]
    by_cases hz : t = 0
    · subst t
      simp [blocks,sideBlock]
    · obtain ⟨v,hv⟩ := ih (by omega)
      rw [hv,List.cons_append]
      exact ⟨_,rfl⟩

lemma side_period (a : ℕ) {b : ℕ} (hb : 0 < b) :
    physicalWord n false a b = copies (blocks (sideBlock (4*n*a)) n) (2*b) := by
  have hn : 0 < n := NeZero.pos n
  rw [← repeated _ (periodic_side _) b]
  obtain ⟨v,hv⟩ := unclipped (n:=n) (4*n*a) (2*n*b) (by positivity)
  simp [physicalWord,Arms.side,hv]

lemma chord_period (n : ℕ) [NeZero n] (a b : ℕ) :
    physicalWord n true a b =
      copies (blocks (largeBlock (4*n*a)) n) (2*b) ++
      copies (blocks (smallBlock (4*n*a)) n) (2*b) := by
  rw [physicalWord,if_pos rfl,Arms.chord,
    repeated _ (periodic_large _),repeated _ (periodic_small _)]

end Polygon.Transfer.Shear.Core.Arms
