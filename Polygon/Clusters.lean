import Polygon.ClusterConvergence

/-! # Reference cutoffs for a discrete spectrum -/

noncomputable section
namespace Polygon.Clusters
open Real Filter
open scoped Topology

variable {x : ℕ → ℕ → ℝ} {t : ℝ}

/-- A summable heat series forces eigenvalues to diverge. -/
theorem spectrum_tendsto {z : ℕ → ℝ} (ht : 0 < t)
    (hs : Summable (fun j => exp (-t*z j))) : Tendsto z atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (exp_pos (-t*M)))] with j hj
  have h : -t*z j < -t*M := Real.exp_lt_exp.mp hj
  by_contra! h'
  linarith only [h,mul_le_mul_of_nonneg_left h'.le ht.le]

/-- Cut immediately before the first reference eigenvalue strictly above H.
All multiplicities of every retained reference eigenvalue stay together. -/
theorem reference_cuts {z : ℕ → ℝ} (hz : Monotone z)
    (ht : 0 < t) (hs : Summable (fun j => exp (-t*z j)))
    (hx : ∀ j, Tendsto (fun i => x i j) atTop (𝓝 (z j))) :
    ∃ m : ℕ → ℕ, (∀ H j, j < m H ↔ z j ≤ (H:ℝ)) ∧
      (∀ H : ℕ, ∀ᶠ i in atTop, (H:ℝ) ≤ x i (m H)) ∧ Tendsto m atTop atTop := by
  have hu (H : ℕ) : ∃ j, (H:ℝ) < z j :=
    ((spectrum_tendsto ht hs).eventually_gt_atTop H).exists
  let m := fun H => Nat.find (hu H)
  have he (H j : ℕ) : j < m H ↔ z j ≤ H := by
    constructor
    · intro h
      exact le_of_not_gt (Nat.find_min (hu H) h)
    · intro h
      by_contra! hn
      exact (Nat.find_spec (hu H)).not_ge ((hz hn).trans h)
  refine ⟨m,he,?_,?_⟩
  · intro H
    exact ((hx (m H)).eventually (lt_mem_nhds (Nat.find_spec (hu H)))).mono
      (fun _ h => h.le)
  · refine tendsto_atTop.2 fun j => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (z j)] with H h
    exact ((he H j).mpr h).le

end Polygon.Clusters
