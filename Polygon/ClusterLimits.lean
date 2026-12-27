import Mathlib

/-! # Passing from finite cluster limits to a full trace limit

A nonnegative tail gives a one-sided inequality at the first time. If each
fixed cutoff eventually admits a common exponential estimate, reference
totals converging at the first time suffice for equality at a later time.
The index beyond which the estimate holds may depend on the cutoff.
-/

noncomputable section
namespace Polygon.Clusters
open Filter Real
open scoped Topology

variable {S : ℕ → ℕ → ℝ} {L L₀ c : ℕ → ℝ} {a b a₀ C δ : ℝ}

theorem limit_le (hL : Tendsto L atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i => S i H) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b))
    (h : ∀ H, ∀ᶠ i in atTop, 0 ≤ L i - S i H) :
    b ≤ a := by
  refine le_of_tendsto hc (Eventually.of_forall fun H => ?_)
  exact le_of_tendsto_of_tendsto (hS H) hL ((h H).mono fun _ hi => sub_nonneg.mp hi)

theorem limit_eq (hL : Tendsto L atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i => S i H) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b))
    (hL₀ : Tendsto L₀ atTop (𝓝 a₀)) (hδ : 0 < δ)
    (h : ∀ H, ∀ᶠ i in atTop,
      0 ≤ L i - S i H ∧ L i - S i H ≤ C * Real.exp (-δ * H) * L₀ i) :
    a = b := by
  have hb := limit_le hL hS hc (fun H => (h H).mono fun _ hi => hi.1)
  have hu (H : ℕ) : a - c H ≤ C * Real.exp (-δ * H) * a₀ :=
    le_of_tendsto_of_tendsto (hL.sub (hS H)) (hL₀.const_mul _)
      ((h H).mono fun _ hi => hi.2)
  have he : Tendsto (fun H : ℕ => Real.exp (-δ * H)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ))
  have he' : Tendsto (fun H : ℕ => C * Real.exp (-δ * H) * a₀) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (he.const_mul C).mul_const a₀
  exact le_antisymm (sub_nonpos.mp (le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub hc) he' (Eventually.of_forall hu))) hb

end Polygon.Clusters
