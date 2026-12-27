import Polygon.CornerRateBrownianBorel

/-! The finite-net interpolants converge uniformly almost surely and
agree in the limit with the prescribed evaluations at each fixed time. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace ApproxMotion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def interp (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : RPath :=
  (grid n).lift (fun i => B (clock i.val) ω)

lemma uniform (h : IsPreBrownianReal B μ) :
    ∀ᵐ ω ∂μ, CauchySeq (fun n => interp B n ω) := by
  let t : T := ⟨0,by simp⟩
  filter_upwards [eventual_control h t] with ω hw
  apply cauchySeq_of_summable_dist
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  filter_upwards [hw] with n hn
  rw [Real.norm_of_nonneg dist_nonneg]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro u
  rw [dist_comm]
  refine nearby (grid n) _ _ _ ?_
  intro i hi
  rw [dist_comm]
  refine nearby (grid (n+1)) _ _ _ ?_
  intro j hj
  have h₁ : i.val ∈ test t n := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ i.property)
  have h₂ : j.val ∈ test t n := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ j.property)
  apply hn _ h₁ _ h₂
  have hk : radius (n+1) ≤ radius n :=
    pow_right_anti₀ (by norm_num) (by norm_num) (Nat.le_succ n)
  rw [dist_comm] at hi
  linarith [dist_triangle i.val u j.val]

lemma pointwise (h : IsPreBrownianReal B μ) (t : T) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => interp B n ω t) atTop (𝓝 (B (clock t) ω)) := by
  filter_upwards [eventual_control h t] with ω hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hw] with n hn
  rw [dist_comm]
  refine nearby (grid n) _ _ _ ?_
  intro i hi
  apply hn _ (Finset.mem_insert_self _ _) _
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ i.property))
  linarith [dist_nonneg (x := t) (y := i.val)]

theorem modification (h : IsPreBrownianReal B μ) :
    ∃ X : Ω → RPath, ∀ t : T, (fun ω => X ω t) =ᵐ[μ] B (clock t) := by
  let X := fun ω => limUnder atTop (fun n => interp B n ω)
  refine ⟨X,fun t => ?_⟩
  filter_upwards [uniform h,pointwise h t] with ω hw ht
  have hl : Tendsto (fun n => interp B n ω) atTop (𝓝 (X ω)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hw)
  exact tendsto_nhds_unique ((continuous_eval_const t).continuousAt.tendsto.comp hl) ht

end ApproxMotion
end Polygon.CornerRate.Construction
