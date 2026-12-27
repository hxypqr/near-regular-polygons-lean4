import Polygon.OrbitShearAxisFrames

/-! Passing from single-step developments to reduced words, merging
positive runs without changing the matrix or the chord data. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
local notation "dev" => Compression.develop
variable {n : ℕ}

lemma merge (r : Fin 2) (s t : ℕ) :
    (Block.shear r s : Block n).matrix * (Block.shear r t).matrix =
      (Block.shear r (s+t+1)).matrix := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [Block.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma prepend (b : Block n) (l : List (Block n)) (hc : l.IsChain compatible) :
    ∃ z : List (Block n), z.IsChain compatible ∧ dev z = b.matrix * dev l := by
  cases l with
  | nil => exact ⟨[b],by simp,rfl⟩
  | cons c l =>
    have hey (h : compatible b c) : (b :: c :: l).IsChain compatible :=
      List.isChain_cons_cons.mpr ⟨h,hc⟩
    by_cases h : compatible b c
    · exact ⟨_,hey h,rfl⟩
    cases b with
    | middle _ _ _ => cases c <;> exact False.elim (h trivial)
    | shear r s =>
      cases c with
      | middle _ _ _ => exact False.elim (h trivial)
      | shear i t =>
        have he : r = i := Classical.byContradiction h
        subst i
        refine ⟨.shear r (s+t+1) :: l, ?_, ?_⟩
        · cases l with
          | nil => simp
          | cons a l =>
            rw [List.isChain_cons_cons] at hc ⊢
            cases a <;> exact hc
        · change (Block.shear r (s+t+1) : Block n).matrix * dev l =
            (Block.shear r s).matrix * ((Block.shear r t).matrix * dev l)
          rw [← Matrix.mul_assoc,merge]

lemma reduce (l : List (Block n)) :
    ∃ z : List (Block n), z.IsChain compatible ∧ dev z = dev l := by
  induction l with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons b l ih =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨w,hw,h⟩ := prepend b z hz
    exact ⟨w,hw,h.trans (by rw [he]; rfl)⟩

end Polygon.Transfer.Shear.Axis
