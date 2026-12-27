import Polygon.CornerRateBrownianUnitLaw

/-! A real Brownian motion on the entire nonnegative half-line.
Continuous modifications on increasing intervals agree simultaneously
by comparing each pair at a countable dense sequence of times. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace ApproxMotion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma modification_on (h : IsPreBrownianReal B μ) (a : ℝ≥0) (ha : 0 < a) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Y t ω)) ∧
      ∀ t ≤ a, Y t =ᵐ[μ] B t := by
  obtain ⟨X,hX⟩ := modification (h.smul ha.ne')
  let s := fun t : ℝ≥0 => (⟨((min t a / a : ℝ≥0) : ℝ),by
    refine ⟨by positivity,?_⟩
    exact_mod_cast (div_le_one ha).mpr (min_le_right t a)⟩ : T)
  have hs : Continuous s := by unfold s; fun_prop
  refine ⟨fun t ω => √(a:ℝ) * X ω (s t),fun ω =>
    continuous_const.mul ((X ω).continuous.comp hs),?_⟩
  intro t ht
  have he : a * clock (s t) = t := by
    change a * (min t a / a) = t
    rw [min_eq_left ht,mul_div_cancel₀ _ ha.ne']
  filter_upwards [hX (s t)] with ω hω
  change X ω (s t) = (√(a:ℝ))⁻¹ * B (a * clock (s t)) ω at hω
  rw [hω,he,mul_inv_cancel_left₀ (by positivity)]

theorem all_times (h : IsPreBrownianReal B μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y μ := by
  let c := fun n : ℕ => ((n : ℝ≥0)+1)
  choose X hc hx using fun n => modification_on h (c n) (by unfold c; positivity)
  have ht : ∀ t : ℝ≥0, ∃ n, t < c n := by
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ⟨n,hn.trans (lt_add_one _)⟩
  choose k hk using ht
  let Y := fun t => X (k t) t
  refine ⟨Y,⟨h.congr (fun t => (hx (k t) _ (hk t).le).symm),?_⟩⟩
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let r := fun (n m : ℕ) (t : ℝ≥0) => min t (min (c n) (c m))
  have hr (n m : ℕ) : Continuous (r n m) := by unfold r; fun_prop
  have hpair : ∀ᵐ ω ∂μ, ∀ n m i, X n (r n m (d i)) ω = X m (r n m (d i)) ω := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ?_
    have hle : r n m (d i) ≤ min (c n) (c m) := min_le_right _ _
    exact (hx n _ (hle.trans (min_le_left _ _))).trans
      (hx m _ (hle.trans (min_le_right _ _))).symm
  filter_upwards [hpair] with ω hω
  have he (n m : ℕ) (t : ℝ≥0) (hn : t ≤ c n) (hm : t ≤ c m) : X n t ω = X m t ω := by
    have hh := hd.equalizer ((hc n ω).comp (hr n m)) ((hc m ω).comp (hr n m))
      (funext (hω n m))
    have eq : r n m t = t := min_eq_left (le_min hn hm)
    simpa only [Function.comp_apply,eq] using congrFun hh t
  apply continuous_iff_continuousAt.mpr
  intro t
  refine (hc (k t) ω).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (hk t)] with s hs
  exact he _ _ s hs.le (hk s).le

attribute [local instance] ProjectiveMotion.cubeSpace ProjectiveMotion.cubeBorel

theorem real_brownian_exists :
    ∃ (μ : Measure ProjectiveMotion.Cube) (B : ℝ≥0 → ProjectiveMotion.Cube → ℝ),
      IsBrownianReal B μ := by
  obtain ⟨μ,h⟩ := ProjectiveMotion.pre_exists
  exact ⟨μ,all_times h⟩

end ApproxMotion
end Polygon.CornerRate.Construction
