import Polygon.OrbitShearAxisVector

/-! The frame of a reset word and its evaluation at the original
exponent. The frame depends only on the data counted by Compression. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression Finset
local notation "dev" => Compression.develop
variable {n : ℕ}

def scalar (f : Fin n → ℕ) : ℝ := (∑ j, (f j : Unfolding.ground n) * u n j).val

lemma scalar_eq (w : Compression.Chain n) : scalar w.coefficients = w.scalar.val := by
  have hs : w.indices ⊆ range n := fun j hj => mem_range.mpr (w.valid j hj).2
  have ha : range n ∩ w.indices = w.indices := inter_eq_right.mpr hs
  unfold scalar Compression.Chain.scalar
  congr 1
  let f := fun i : ℕ => if i ∈ w.indices then
    (w.mult i : Unfolding.ground n) * u n i else 0
  calc
    _ = ∑ j : Fin n, f j := by
      apply sum_congr rfl
      intro j _
      by_cases h : j.val ∈ w.indices <;> simp [Compression.Chain.coefficients, f, h]
    _ = _ := by rw [Fin.sum_univ_eq_sum_range]; unfold f; rw [sum_ite_mem, ha]

private def unused : Run n :=
  ⟨1, 0, 1, one_ne_zero, one_ne_zero, [], by
    simp [direction, Compression.develop, Q_val]⟩

def read (hn : 5 ≤ n) (hne : n ≠ 6) (f : Fin n → ℕ) (l : List (Block n))
    (j : ℕ) : Run n :=
  match l.drop j with
  | .shear r _ :: b =>
    let D := view hn (scalar f) (l.take j) b r
    if h : 0 < D.Y then D.run hn hne h else unused
  | _ => unused

lemma split {l : List (Block n)} {c : Block n} {j : ℕ} (h : l[j]? = some c) :
    ∃ a b : List (Block n), l = a ++ c :: b ∧ j = a.length := by
  induction l generalizing j with
  | nil => simp at h
  | cons d l ih =>
    cases j with
    | zero =>
      simp at h
      subst d
      exact ⟨[],l,rfl,rfl⟩
    | succ j =>
      obtain ⟨a,b,ha,hj⟩ := ih (by simpa using h)
      exact ⟨d :: a, b, by simp [ha], by simp [hj]⟩

lemma read_reset (hn : 5 ≤ n) (hne : n ≠ 6) (w : Compression.Chain n)
    (a l : List (Block n)) (r : Fin 2) (t : ℕ)
    (hw : w.blocks = a ++ .shear r t :: l)
    (hy : 0 < (view hn w.scalar.val a l r).Y) :
    read hn hne w.coefficients (w.blocks.set a.length (.shear r 0)) a.length =
      (view hn w.scalar.val a l r).run hn hne hy := by
  rw [hw, List.set_append_right _ _ le_rfl, Nat.sub_self]
  simp only [List.set_cons_zero, read, List.drop_left, List.take_left, scalar_eq]
  exact dif_pos hy

end Polygon.Transfer.Shear.Axis
