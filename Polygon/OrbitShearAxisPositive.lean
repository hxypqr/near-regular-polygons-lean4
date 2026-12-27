import Polygon.OrbitShearAxisMatrix

/-! Positivity of the transverse component follows from reduction
and deletion of any final shear fixing the initial vector. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
local notation "dev" => Compression.develop
variable {n : ℕ}

lemma norm_pos (hn : 5 ≤ n) (hne : n ≠ 6) (l : List (Block n)) :
    0 < (direction l).val := by
  obtain ⟨T⟩ := exists_contract hn hne
  rw [direction, Q_val]
  rcases column T hn l with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp [ha,hb]
  · have hc := zero_lt_one.trans_le (at_least_one (j := 2) hn (by omega) (by omega))
    positivity

private lemma tail_pos (hn : 5 ≤ n) (hne : n ≠ 6) (l : List (Block n))
    (r : Fin 2) (t : ℕ) (hc : (Block.shear r t :: l).IsChain compatible)
    (hl : Normal (Block.shear r t :: l)) :
    0 < (dev l (1-r) 0).val := by
  obtain ⟨T⟩ := exists_contract hn hne
  fin_cases r
  · change 0 < (dev l 1 0).val
    cases l with
    | nil => exact False.elim (hl rfl)
    | cons b l =>
      have h : 0 < (b.matrix 1 0).val := by
        have hh := (List.isChain_cons_cons.mp hc).1
        cases b with
        | middle k hk hk' =>
          exact zero_lt_one.trans_le (at_least_one hn (by omega) (by omega))
        | shear i t' =>
          fin_cases i
          · exact False.elim (hh rfl)
          · simpa [Block.matrix] using zero_lt_one.trans_le (strong_run T hn t').1
      change 0 < ((b.matrix * dev l) 1 0).val
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rcases column T hn l with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · simpa [ha,hb] using h
      · simp only [Subfield.coe_add, Subfield.coe_mul]
        exact add_pos (mul_pos h ha) (mul_pos (zero_lt_one.trans_le (b.diag hn 1)) hb)
  · change 0 < (dev l 0 0).val
    rcases column T hn l with ⟨ha,_⟩ | ⟨ha,_⟩
    · simp [ha]
    · exact ha

lemma transverse (hn : 5 ≤ n) (hne : n ≠ 6) (a l : List (Block n))
    (r : Fin 2) (t : ℕ) (hc : (a ++ Block.shear r t :: l).IsChain compatible)
    (hl : Normal (a ++ Block.shear r t :: l)) :
    0 < (dev l (1-r) 0).val := by
  induction a with
  | nil => exact tail_pos hn hne l r t hc hl
  | cons b a ih =>
    apply ih hc.tail
    cases a with
    | nil => exact hl
    | cons _ _ => exact hl

end Polygon.Transfer.Shear.Axis
