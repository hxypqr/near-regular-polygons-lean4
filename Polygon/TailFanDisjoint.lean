import Polygon.TailFanMap

/-! Each normalized edge functional dominates all the others on its
central triangle. The inequality becomes strict in the interior. -/
noncomputable section
namespace Polygon.Tail.Fan
open Selection Set Filter
open scoped Topology

variable {n : ℕ} [NeZero n]

private def edgeForm (v : Fin n → Plane) (i : Fin n) : Plane →ₗ[ℝ] ℝ where
  toFun x := (wedge (v i) x + wedge x (v (i+1))) / wedge (v i) (v (i+1))
  map_add' := by intro x y; simp [wedge]; ring
  map_smul' := by intro a x; simp [wedge]; ring

private lemma edge_values {v : Fin n → Plane}
    (A : ∀ i, 0 < wedge (v i) (v (i+1))) (i : Fin n) :
    edgeForm v i (v i) = 1 ∧ edgeForm v i (v (i+1)) = 1 := by
  have hz (x : Plane) : wedge x x = 0 := by unfold wedge; ring
  simp [edgeForm,hz,(A i).ne']

private lemma edge_dominates {v : Fin n → Plane}
    (A : ∀ i, 0 < wedge (v i) (v (i+1)))
    (B : ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
      wedge (v i) (v j) + wedge (v j) (v (i+1)) < wedge (v i) (v (i+1)))
    (i j : Fin n) {p : Plane} (hp : p ∈ convexHull ℝ {0, v i, v (i+1)}) :
    edgeForm v j p ≤ edgeForm v i p := by
  have h (k : Fin n) : edgeForm v j (v k) ≤ 1 := by
    by_cases h₁ : k = j
    · rw [h₁,(edge_values A j).1]
    by_cases h₂ : k = j+1
    · rw [h₂,(edge_values A j).2]
    exact ((div_lt_one (A j)).mpr (B j k h₁ h₂)).le
  have hc : Convex ℝ {x | edgeForm v j x ≤ edgeForm v i x} := by
    intro x hx y hy a b ha hb _
    change edgeForm v j (a • x + b • y) ≤ edgeForm v i (a • x + b • y)
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    exact add_le_add (smul_le_smul_of_nonneg_left hx ha) (smul_le_smul_of_nonneg_left hy hb)
  refine convexHull_min ?_ hc hp
  intro x hx
  change edgeForm v j x ≤ edgeForm v i x
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [map_zero,map_zero]
  · rw [(edge_values A i).1]
    exact h i
  rw [(edge_values A i).2]
  exact h (i+1)

private lemma strict_inside {s : Set Plane} {p q : Plane} {f g : Plane →ₗ[ℝ] ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) (hq : f q < g q) (hp : p ∈ interior s) :
    f p < g p := by
  have hc : Continuous (fun t : ℝ => p - t • q) := by fun_prop
  have ht : Tendsto (fun t : ℝ => p - t • q) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hm⟩ := (hpos.and (ht.eventually_mem (mem_interior_iff_mem_nhds.mp hp))).exists
  have hh := h _ hm
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  linarith [mul_lt_mul_of_pos_left hq ht']

theorem disjoint (hn : 3 ≤ n) (v : Fin n → Plane)
    (A : ∀ i, 0 < wedge (v i) (v (i+1)))
    (B : ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
      wedge (v i) (v j) + wedge (v j) (v (i+1)) < wedge (v i) (v (i+1))) :
    Pairwise fun i j => Disjoint (interior (convexHull ℝ {0, v i, v (i+1)}))
      (interior (convexHull ℝ {0, v j, v (j+1)})) := by
  intro i j hij
  have hw : ∃ q, edgeForm v j q < edgeForm v i q := by
    by_cases h : i = j+1
    · have h₁ : i+1 ≠ j := by
        intro he
        rw [h,add_assoc] at he
        have hz : (1 : Fin n) + 1 = 0 := add_left_cancel (he.trans (add_zero j).symm)
        have hc := congrArg Fin.val hz
        rw [Fin.val_add,Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 1+1 < n)] at hc
        omega
      have h₂ : i+1 ≠ j+1 := fun he => hij (add_right_cancel he)
      refine ⟨v (i+1),?_⟩
      rw [(edge_values A i).2]
      exact (div_lt_one (A j)).mpr (B j (i+1) h₁ h₂)
    refine ⟨v i,?_⟩
    rw [(edge_values A i).1]
    exact (div_lt_one (A j)).mpr (B j i hij h)
  obtain ⟨q,hq⟩ := hw
  apply Set.disjoint_left.mpr
  intro p hp hp'
  exact (strict_inside (fun _ => edge_dominates A B i j) hq hp).not_ge
    (edge_dominates A B j i (interior_subset hp'))

end Polygon.Tail.Fan
