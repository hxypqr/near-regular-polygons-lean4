import Polygon.CapacityLimit

/-! Normalizing by the ground-state eigenvalue cost. -/
noncomputable section
namespace Polygon.Capacity
open Filter Finset
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma Pair.energy_pos {x y : ℕ → ℝ} (P : Pair H V x y)
    (hx : 0 < x 0) (hy : Monotone y) (h : x 0 < y 0) : 0 < P.energy 0 := by
  have hy₀ := hx.trans h
  have hb (k : ℕ) : 0 ≤ (y k)⁻¹ ∧ (y k)⁻¹ ≤ (y 0)⁻¹ :=
    ⟨(inv_pos.mpr (hy₀.trans_le (hy (Nat.zero_le k)))).le,inv_anti₀ hy₀ (hy (Nat.zero_le k))⟩
  have ht := (complement (b := fun k => (y k)⁻¹) (P.overlap_nonneg 0)
    (inv_pos.mpr hy₀).le hb (fun n => P.row 0 (range n)) (P.expansion _) ∅).2
  simp only [sum_empty,sub_zero,mul_one] at ht
  rw [P.energy_eq,P.diag_eq]
  exact mul_pos (sq_pos_of_pos hx) (sub_pos.mpr (lt_of_le_of_lt ht (inv_strictAnti₀ hx h)))

variable {x y : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (P : ∀ i, Pair H V (x i) (y i)) (S : Spectra x y z)

include S

lemma ground_pos (h : ∀ i, x i 0 < y i 0) (i : ℕ) : 0 < (P i).energy 0 :=
  (P i).energy_pos (S.xpos i 0) (S.ymono i) (h i)

theorem ground_ratio (h : ∀ i, x i 0 < y i 0) (hs : z 0 < z 1)
    (hD : Tendsto (fun i => ‖(P i).D‖) atTop (𝓝 0)) :
    Tendsto (fun i => (y i 0-x i 0)/(P i).energy 0) atTop (𝓝 1) := by
  have he (j : ℕ) : j ∈ ({0} : Finset ℕ) ↔ z j = z 0 := by
    rw [mem_singleton]
    refine ⟨fun e => by rw [e],fun e => ?_⟩
    by_contra hne
    exact (hs.trans_le (S.zmono (Nat.one_le_iff_ne_zero.mpr hne))).ne e.symm
  have ht := cluster_energy P S hD (ground_pos P S h) ⟨0,rfl⟩ he
    (q := fun _ => 1) (by
      intro j hj
      have hj' := mem_singleton.mp hj
      subst j
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        (div_self (ground_pos P S h i).ne').symm))
  simpa using ht

/-- The projection energy can be computed first at the ground-state scale,
with no hypothesis identifying that scale with the eigenvalue cost. -/
theorem normalized_shifts {q : ℕ → ℝ} (h : ∀ i, x i 0 < y i 0) (hs : z 0 < z 1)
    (hD : Tendsto (fun i => ‖(P i).D‖) atTop (𝓝 0))
    (hq : ∀ j, Tendsto (fun i => (P i).energy j / (P i).energy 0) atTop (𝓝 (q j)))
    (Λ : Set.range z) (J : Finset ℕ) (hJ : ∀ j, j ∈ J ↔ z j = Λ.val) :
    Tendsto (fun i => (∑ j ∈ J, (y i j - x i j))/(y i 0-x i 0)) atTop
      (𝓝 (∑ j ∈ J, q j)) := by
  have hc := cluster_energy P S hD (ground_pos P S h) Λ.property hJ (fun j _ => hq j)
  have ht := hc.div (ground_ratio P S h hs hD) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (ground_pos P S h i).ne' _ _

end Polygon.Capacity

