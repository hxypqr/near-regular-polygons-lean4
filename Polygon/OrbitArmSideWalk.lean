import Polygon.OrbitArmWalkSide

/-! # Traversal of all side blocks after the initial reflection is removed -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n m : ℕ} [NeZero n] {T Z X l : ℝ} {b e : Plane} {p : List (Fin n)} {i : Fin n}

lemma side_blocks_step {t : ℕ} (ht : 0 < t) (m : ℕ) :
    (blocks (sideBlock (n:=n) m) (t+1)).drop 1 =
      ((blocks (sideBlock m) t).drop 1 ++ [2*(t:Fin n)]) ++
        row (2*(t:Fin n)+1) 2 (m+1) := by
  rw [blocks_succ,List.append_assoc]
  have h : 1 ≤ (blocks (sideBlock (n:=n) m) t).length := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [blocks_succ,List.length_append,sideBlock,List.length_cons]
    omega
  rw [List.drop_append_of_le_length h]
  rfl

theorem side_walk (hn : 5 ≤ n) (hm : Cycle n m) {r : ℕ} (hr : 0 < r) :
    ∃ T : ℝ, T + 1/2 = gentle n m r * (r*w n 2) ∧
      Track (vertex n 0) (axis false (0:Fin n)) 1 (gentle n m r) (r*w n 2)
        ((blocks (sideBlock m) r).drop 1)
        (2*(r:Fin n)) 0 (-1) T (r*w n 2) := by
  have hl : 0 < (r:ℝ) := by exact_mod_cast hr
  have hw := (base hn).2.1
  have hx := mul_pos hl hw
  let A := vertex n (0:Fin n)
  let E := axis false (0:Fin n)
  have h₁ (t : ℕ) (ht : t ≤ r) (hp : 0 < t) :
      Track A E 1 (gentle n m r) (r*w n 2)
        ((blocks (sideBlock m) t).drop 1) (2*(t:Fin n)) 0 (-1)
        (sideT n m (t*w n 2)) (t*w n 2) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have he : (t:ℝ)*w n 2 + w n 2 ≤ r*w n 2 := by
        rw [← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hw.le
      by_cases ht' : t = 0
      · subst t
        simp only [Nat.cast_zero,zero_mul] at he
        have hu := side_begin hn (gentle n m r) hx
        rw [show (1:ℝ)/2 = sideT n m 0 by simp [sideT]] at hu
        have hh := hu.side_long hn hm hl le_rfl he
        simpa [blocks,sideBlock,List.range_succ,A,E,one_add_one_eq_two] using hh
      · have hpos : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht'
        have hu := (ih (by omega) (by omega)).side_seam hn hl (mul_pos hpos hw)
          (by linarith)
        have hv := hu.side_long hn hm hl (mul_pos hpos hw).le he
        rw [side_blocks_step (by omega),Nat.cast_succ (R:=ℝ),add_one_mul,
          Nat.cast_succ (R:=Fin n),
          show (2:Fin n)*((t:Fin n)+1) = 2*(t:Fin n)+1+1 by ring]
        exact hv
  refine ⟨_,?_,h₁ r le_rfl hr⟩
  rw [gentle,add_mul,div_mul_cancel₀ _ hx.ne',sideT]
  ring

end Polygon.Transfer.Shear.Core.Arms
