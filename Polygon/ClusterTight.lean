import Polygon.ClusterLimits

/-! # Tightness at later times from a single bounded reference time -/

noncomputable section
namespace Polygon.Clusters
open Real Filter Finset
open scoped Topology

/-- A converging sequence of partial sums at each cutoff, together with
positivity and a limiting total, gives a summable limiting series. -/
theorem sum_control {α : Type} {f : α → ℝ} {s : ℕ → Finset α}
    {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {a : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hs : Tendsto s atTop atTop)
    (hL : Tendsto L atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i => S i H) atTop (𝓝 (∑ j ∈ s H, f j)))
    (h : ∀ H, ∀ᶠ i in atTop, 0 ≤ L i - S i H) :
    Summable f ∧ (∑' j, f j) ≤ a := by
  have hb (J : Finset α) : ∑ j ∈ J, f j ≤ a := by
    obtain ⟨H,hH⟩ := (hs.eventually_ge_atTop J).exists
    exact (sum_le_sum_of_subset_of_nonneg hH (fun j _ _ => hf j)).trans
      (le_of_tendsto_of_tendsto (hS H) hL ((h H).mono fun _ hi => sub_nonneg.mp hi))
  have ha := summable_of_sum_le hf hb
  exact ⟨ha,ha.tsum_le_of_sum_le hb⟩

/-- At later times no prior convergence assumption on the full total
is needed. For the upper bound first fix a sufficiently large cutoff,
then pass to large sequence indices at that one cutoff. -/
theorem limit_of_tail {S : ℕ → ℕ → ℝ} {L L₀ c : ℕ → ℝ} {a₀ b C δ : ℝ}
    (hS : ∀ H, Tendsto (fun i => S i H) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b)) (hL₀ : Tendsto L₀ atTop (𝓝 a₀)) (hδ : 0 < δ)
    (h : ∀ H, ∀ᶠ i in atTop,
      0 ≤ L i - S i H ∧ L i - S i H ≤ C * Real.exp (-δ * H) * L₀ i) :
    Tendsto L atTop (𝓝 b) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro u hu
    obtain ⟨H,hH⟩ := (hc.eventually (lt_mem_nhds hu)).exists
    filter_upwards [(hS H).eventually (lt_mem_nhds hH),h H] with i hi hx
    exact hi.trans_le (sub_nonneg.mp hx.1)
  · intro v hv
    have he : Tendsto (fun H : ℕ => Real.exp (-δ * H)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_mul] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hδ))
    have ht : Tendsto (fun H : ℕ => c H + C * Real.exp (-δ * H) * a₀) atTop (𝓝 b) := by
      simpa only [mul_zero,zero_mul,add_zero] using hc.add ((he.const_mul C).mul_const a₀)
    obtain ⟨H,hH⟩ := (ht.eventually (gt_mem_nhds hv)).exists
    have hu := (hS H).add (hL₀.const_mul (C*Real.exp (-δ*H)))
    filter_upwards [hu.eventually (gt_mem_nhds hH),h H] with i hi hx
    exact lt_of_le_of_lt (sub_le_iff_le_add'.mp hx.2) hi

end Polygon.Clusters
