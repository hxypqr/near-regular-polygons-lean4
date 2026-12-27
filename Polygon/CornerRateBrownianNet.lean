import Polygon.CornerRateScalarBM

/-! Explicit finite nets for a continuous modification. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

attribute [local instance] realSpace realBorel

namespace ApproxMotion

def radius (n : ℕ) := ((1:ℝ)/16)^n
def level (n : ℕ) := ((1:ℝ)/2)^n


lemma grid_exists (n : ℕ) : ∃ M : Mesh (radius n), M.nodes.card ≤ 2 * 16^n := by
  classical
  let N := (16:ℕ)^n
  have hN : 0 < N := by unfold N; positivity
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  let F := fun i : Fin (N+1) => (⟨i.val/(N:ℝ),by
    refine ⟨by positivity,(div_le_one hp).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ i.isLt⟩ : T)
  let S := Finset.univ.image F
  have hc : ∀ u : T, ∃ t : S, dist u t.val < radius n := by
    intro u
    have hu : 0 ≤ u.val * N := mul_nonneg u.property.1 hp.le
    have hle : u.val * N ≤ N := mul_le_of_le_one_left hp.le u.property.2
    let i : Fin (N+1) := ⟨⌊u.val * N⌋₊,Nat.lt_succ_of_le
      (by exact_mod_cast (Nat.floor_le hu).trans hle)⟩
    refine ⟨⟨F i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
    change dist u.val ((⌊u.val * N⌋₊:ℝ)/N) < radius n
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Nat.floor_le hu)))]
    have he : radius n = 1/N := by unfold radius N; rw [div_pow,one_pow]; norm_cast
    rw [he,sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hp,add_comm]
    exact Nat.lt_floor_add_one _
  refine ⟨⟨S,hc⟩,?_⟩
  have hh : S.card ≤ N + 1 := by simpa using Finset.card_image_le (s := Finset.univ) (f := F)
  change S.card ≤ 2*N
  omega

def grid (n : ℕ) := (grid_exists n).choose

lemma grid_count (n : ℕ) : (grid n).nodes.card ≤ 2*16^n := (grid_exists n).choose_spec

lemma nearby {r ε : ℝ} (M : Mesh r) (x : M.nodes → ℝ) (z : ℝ)
    (u : T) (h : ∀ i : M.nodes, dist u i.val < r → dist z (x i) ≤ ε) :
    dist z (M.lift x u) ≤ ε := by
  rw [Real.dist_eq,M.lift_apply]
  calc
    _ = |∑ i, (z - x i) * M.weight i u| := by
      simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,M.weights,mul_one]
    _ ≤ ∑ i, |(z - x i) * M.weight i u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * M.weight i u := by
      apply Finset.sum_le_sum
      intro i _
      have hi : 0 ≤ M.weight i u := div_nonneg (le_max_right _ _) (M.positive u).le
      rw [abs_mul,abs_of_nonneg hi]
      by_cases ht : dist u i.val < r
      · exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (h i ht)) hi
      have hz : M.weight i u = 0 := by
        simp [Mesh.weight,Mesh.bump,max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]
      simp [hz]
    _ = ε := by rw [← Finset.mul_sum,M.weights,mul_one]

end ApproxMotion
end Polygon.CornerRate.Construction
