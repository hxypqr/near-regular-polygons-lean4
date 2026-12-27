import Polygon.TailFanMap

/-! Every direction is bracketed by two consecutive rays of a centered
cyclic family. No convexity or nondegeneracy of the family is needed. -/

namespace Polygon.Tail.Fan
open Selection
open scoped Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem crossing (v : Fin n → Plane) (h : (∑ i, v i) = 0) (x : Plane) :
    ∃ i, 0 ≤ wedge (v i) x ∧ 0 ≤ wedge x (v (i+1)) := by
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun y => wedge y x
      map_add' := by intro y z; simp [wedge]; ring
      map_smul' := by intro a y; simp [wedge]; ring }
  have hz : ∑ i, wedge (v i) x = 0 := by
    change ∑ i, L (v i) = 0
    rw [← map_sum,h,map_zero]
  obtain ⟨i,hi⟩ : ∃ i, 0 ≤ wedge (v i) x := by
    by_contra! hn
    exact (Finset.sum_neg (s := Finset.univ) (fun j _ => hn j)
      Finset.univ_nonempty).ne hz
  by_contra! hn
  have step (j : Fin n) (hj : 0 ≤ wedge (v j) x) : 0 < wedge (v (j+1)) x := by
    have hk := hn j hj
    unfold wedge at hk ⊢
    linarith
  have walk (m : ℕ) : 0 ≤ wedge (v (i + (m : Fin n))) x := by
    induction m with
    | zero => simpa using hi
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (step _ ih).le
  have hp (j : Fin n) : 0 < wedge (v j) x := by
    have hk := step _ (walk (j-1-i).val)
    rw [Fin.cast_val_eq_self,show i + (j-1-i) + 1 = j by abel] at hk
    exact hk
  exact (Finset.sum_pos (s := Finset.univ) (fun j _ => hp j)
    Finset.univ_nonempty).ne' hz

end Polygon.Tail.Fan
