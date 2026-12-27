import Mathlib

/-! Partitions of unity built directly from finite metric nets. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

abbrev T := Icc (0:ℝ) 1
abbrev RPath := C(T,ℝ)

local instance realSpace : MeasurableSpace RPath := borel RPath
local instance realBorel : BorelSpace RPath := ⟨rfl⟩

structure Mesh (r : ℝ) where
  nodes : Finset T
  covers : ∀ u : T, ∃ t : nodes, dist u t.val < r

def mesh (n : ℕ) : Mesh (((1:ℝ)/2)^n) := by
  classical
  have h := (isCompact_univ (X := T)).finite_cover_balls
    (show 0 < ((1:ℝ)/2)^n by positivity)
  let S := h.choose
  have hs : S.Finite := h.choose_spec.2.1
  refine ⟨hs.toFinset,?_⟩
  intro u
  obtain ⟨t,ht,hu⟩ := mem_iUnion₂.mp (h.choose_spec.2.2 (mem_univ u))
  exact ⟨⟨t,hs.mem_toFinset.mpr ht⟩,hu⟩

namespace Mesh
variable {r : ℝ} (M : Mesh r)

def bump (i : M.nodes) (u : T) := max (r - dist u i.val) 0

def total (u : T) := ∑ i, M.bump i u

lemma positive (u : T) : 0 < M.total u := by
  obtain ⟨i,hi⟩ := M.covers u
  exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
    ⟨i,Finset.mem_univ _,lt_max_of_lt_left (sub_pos.mpr hi)⟩

def weight (i : M.nodes) : RPath :=
  ⟨fun u => M.bump i u / M.total u,by
    apply Continuous.div
    · unfold bump; fun_prop
    · unfold total bump; fun_prop
    · exact fun u => (M.positive u).ne'⟩

lemma weights (u : T) : ∑ i, M.weight i u = 1 := by
  change ∑ i, M.bump i u / M.total u = 1
  rw [← Finset.sum_div]
  exact div_self (M.positive u).ne'

def lift : (M.nodes → ℝ) →L[ℝ] RPath :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (M.weight i)

lemma lift_apply (x : M.nodes → ℝ) (u : T) :
    M.lift x u = ∑ i, x i * M.weight i u := by
  rw [lift,sum_apply,ContinuousMap.sum_apply]
  rfl

lemma error (f : RPath) (u : T) {ε : ℝ} (_he : 0 < ε)
    (h : ∀ t : T, dist u t < r → dist (f u) (f t) < ε) :
    dist (f u) (M.lift (fun i => f i.val) u) ≤ ε := by
  rw [Real.dist_eq,M.lift_apply]
  calc
    _ = |∑ i, (f u - f i.val) * M.weight i u| := by
      simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,M.weights,mul_one]
    _ ≤ ∑ i, |(f u - f i.val) * M.weight i u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * M.weight i u := by
      apply Finset.sum_le_sum
      intro i _
      have hi : 0 ≤ M.weight i u := div_nonneg (le_max_right _ _) (M.positive u).le
      rw [abs_mul,abs_of_nonneg hi]
      by_cases ht : dist u i.val < r
      · exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (h _ ht).le) hi
      have hz : M.weight i u = 0 := by simp [weight,bump,max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]
      simp [hz]
    _ = ε := by rw [← Finset.mul_sum,M.weights,mul_one]

end Mesh

lemma mesh_limit (f : RPath) :
    Tendsto (fun n => (mesh n).lift (fun i => f i.val)) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  intro u
  exact ((mesh n).error f u (show 0 < ε/2 by positivity)
    (fun t h => hd (h.trans hn))).trans_lt (by linarith)

end Polygon.CornerRate.Construction
