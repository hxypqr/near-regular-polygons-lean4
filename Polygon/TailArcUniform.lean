import Polygon.Basic

/-! # Uniform convergence from summable increments

The first finitely many increments can be arbitrary, even unbounded on
the interval. Uniform convergence only uses the summable tail. -/

noncomputable section
namespace Polygon
namespace Tail
open Set Filter Topology

lemma uniform_of_steps (F : ℕ → ℝ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ‖F (n+1) x - F n x‖ ≤ (((n:ℝ)+1)⁻¹)^2) :
    ∃ g : ℝ → ℝ, TendstoUniformlyOn F g atTop (Icc 0 1) := by
  let D := fun n x => F (n+1) x - F n x
  have hs : Summable (fun n : ℕ => (((n:ℝ)+1)⁻¹)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one,inv_pow] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ)))
  have hu := tendstoUniformlyOn_tsum_of_cofinite_eventually (f:=D) (s:=Icc (0:ℝ) 1)
    hs (by rw [Nat.cofinite_eq_atTop]; exact h)
  refine ⟨fun x => (∑' n, D n x) + F 0 x, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [tendsto_finset_range.eventually
    (Metric.tendstoUniformlyOn_iff.mp hu ε hε)] with n hn x hx
  have he : ∑ i ∈ Finset.range n, D i x = F n x - F 0 x :=
    Finset.sum_range_sub (fun j => F j x) n
  have hh := hn x hx
  rw [he,Real.dist_eq] at hh
  rw [Real.dist_eq]
  convert hh using 2
  ring

end Tail
end Polygon
