import Polygon.OrbitShearOrbitGrowth

/-! # A finite search tree for all bounded positive coefficients -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Fan
open Set
variable {n : ℕ}

def seeds (n B : ℕ) : Set (ℝ × ℝ) :=
  (fun t => (t,(0:ℝ))) '' {t | Vertical n t ∧ t ≤ B} ∪
  (fun t => ((0:ℝ),t)) '' {t | Vertical n t ∧ t ≤ B}

def branches (n : ℕ) (v : Fin n × (ℝ × ℝ)) : ℝ × ℝ :=
  (p n v.1.val v.2.1 v.2.2,q n v.1.val v.2.1 v.2.2)

def level (n B : ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => seeds n B
  | k+1 => seeds n B ∪ branches n '' (Set.univ ×ˢ level n B k)

lemma level_finite (hn : 5 ≤ n) (B k : ℕ) : (level n B k).Finite := by
  have h := finite_vertical hn B
  have hs : (seeds n B).Finite := (h.image _).union (h.image _)
  induction k with
  | zero => exact hs
  | succ k ih => exact hs.union ((Set.finite_univ.prod ih).image (branches n))

lemma seeds_level (n B k : ℕ) : seeds n B ⊆ level n B k := by
  cases k
  · exact Subset.rfl
  · exact Set.subset_union_left

theorem Pair.level_mem (hn : 5 ≤ n) {a b : ℝ} (h : Pair n a b) {B k : ℕ} (hk : k ≤ B)
    (he : a+b ≤ k) : (a,b) ∈ level n B k := by
  induction h generalizing k with
  | left h =>
    apply seeds_level
    exact Or.inl ⟨_,⟨h,by simpa using he.trans (Nat.cast_le.mpr hk)⟩,rfl⟩
  | right h =>
    apply seeds_level
    exact Or.inr ⟨_,⟨h,by simpa using he.trans (Nat.cast_le.mpr hk)⟩,rfl⟩
  | @step a b h i hi ih =>
    rcases step_growth hn hi h with ⟨ha,hb⟩|hg
    · rw [ha,hb] at he ⊢
      exact ih hk he
    cases k with
    | zero =>
      rw [Nat.cast_zero] at he
      obtain ⟨ha,hb⟩ := h.gap hn
      linarith [ha.nonneg,hb.nonneg]
    | succ k =>
      rw [Nat.cast_succ] at he
      exact Or.inr ⟨((⟨i,by omega⟩ : Fin n),(a,b)),
        ⟨mem_univ _,ih (by omega) (by linarith)⟩,rfl⟩

theorem finite_pairs (hn : 5 ≤ n) (B : ℝ) :
    {v : ℝ × ℝ | Pair n v.1 v.2 ∧ v.1+v.2 ≤ B}.Finite := by
  obtain ⟨k,hk⟩ := exists_nat_gt B
  exact (level_finite hn k k).subset fun _ hv => hv.1.level_mem hn le_rfl (hv.2.trans hk.le)

end Polygon.Transfer.Shear.Axis.Fan

