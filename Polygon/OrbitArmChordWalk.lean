import Polygon.OrbitArmWalkLarge
import Polygon.OrbitArmWalkSmall
import Polygon.OrbitArmInterceptEnds

/-! # Traversal of the complete chord with the prescribed physical word -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n m : ℕ} [NeZero n] {T Z X l : ℝ} {b e : Plane} {p : List (Fin n)} {i : Fin n}

variable {a d : ℕ}

theorem chord_walk (hn : 5 ≤ n) (hm : Cycle n m) {r : ℕ} (hr : 0 < r) (hr' : (r:Fin n) = 0) :
    ∃ T : ℝ, T + co n 1 = steep n m r * chordX n r ∧
      Track (vertex n 0) (axis true (0:Fin n)) (-1) (steep n m r) (chordX n r)
        (blocks (largeBlock m) r ++ blocks (smallBlock m) r)
        (1-2*(r:Fin n)) 1 1 T (chordX n r) := by
  have hl : 0 < (r:ℝ) := by exact_mod_cast hr
  have hx : 0 < chordX n r := mul_pos hl (add_pos (big_pos hn) (little_pos hn))
  let A := vertex n (0:Fin n)
  let E := axis true (0:Fin n)
  have h₁ (t : ℕ) (ht : t ≤ r) : ∃ U : ℝ,
      offset n m U (t*bigZ n) = co n 1 ∧
      Track A E (-1) (steep n m r) (chordX n r) (blocks (largeBlock m) t)
        (1-6*(t:Fin n)) 1 1 U (t*bigZ n) := by
    induction t with
    | zero =>
      refine ⟨co n 1,by simp [offset],?_⟩
      simpa [blocks,A,E] using chord_begin hn (steep n m r) hx
    | succ t ih =>
      obtain ⟨U,ho,hu⟩ := ih (by omega)
      have he : (t:ℝ)*bigZ n + bigZ n ≤ r*bigZ n := by
        rw [← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (big_pos hn).le
      have H := hu.large hn hm hl t ho (mul_nonneg (Nat.cast_nonneg _) (big_pos hn).le) he
      rw [blocks_succ,Nat.cast_succ (R:=ℝ),add_one_mul]
      exact H
  have h₂ (t : ℕ) (ht : t ≤ r) : ∃ U : ℝ,
      offset n m U (r*bigZ n + t*littleZ n) = co n 1 ∧
      Track A E (-1) (steep n m r) (chordX n r)
        (blocks (largeBlock m) r ++ blocks (smallBlock m) t)
        (1-2*(t:Fin n)) 1 1 U (r*bigZ n + t*littleZ n) := by
    induction t with
    | zero => simpa [hr',blocks] using h₁ r le_rfl
    | succ t ih =>
      obtain ⟨U,ho,hu⟩ := ih (by omega)
      have he : (r:ℝ)*bigZ n + t*littleZ n + littleZ n ≤ chordX n r := by
        rw [chordX,mul_add,add_assoc,← add_one_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast ht) (little_pos hn).le) _
      have H := hu.small hn hm hl t ho (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (little_pos hn).le)) he
      rw [blocks_succ,← List.append_assoc,Nat.cast_succ (R:=ℝ),add_one_mul,← add_assoc]
      exact H
  have H := h₂ r le_rfl
  rw [← mul_add] at H
  obtain ⟨U,ho,hu⟩ := H
  refine ⟨U,?_,hu⟩
  have hd := (height_split hn hl).2.2
  rw [steep,chordX,add_mul,hd]
  unfold offset at ho
  linarith

end Polygon.Transfer.Shear.Core.Arms
