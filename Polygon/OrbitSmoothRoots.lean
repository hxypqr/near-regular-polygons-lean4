import Polygon.OrbitTransferBand

/-! # The exponential of each ordered eigenvalue and its power sums -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Metric OrbitMark OrbitFactor Tail
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

set_option maxHeartbeats 1000000 in
theorem continuous_roots (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0:space n), ∀ j, ContinuousAt (roots hn hR j) x := by
  filter_upwards [eventually_eventually_nhds.mpr (body_actual hn hR)] with x hx j
  let A := marking hn hR
  have hgap : Tendsto (fun y => gap (body hn hR y) (body hn hR x)) (𝓝 x) (𝓝 0) := by
    have ht : Tendsto (fun y : space n => A.bound * ‖y-x‖) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using (show Continuous (fun y : space n => A.bound * ‖y-x‖) by fun_prop).tendsto x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => gap_nonneg _ _) ?_
    filter_upwards [hx] with y hy
    have h : gap (body hn hR y) (body hn hR x) ≤
        hausdorffDist (body hn hR y).pts (body hn hR x).pts := by
      simpa only [show ⇑(IsometryEquiv.refl Plane) = id from rfl, Set.image_id] using
        gap_le (body hn hR y) (body hn hR x) (IsometryEquiv.refl Plane)
    rw [hy,hx.self_of_nhds] at h
    exact h.trans (A.hull_bound y x)
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  exact Selection.spectral_continuity scaled_inclusion
    (P := fun i => body hn hR (u i)) (hgap.comp hu) j

def values (hn : 3 ≤ n) (hR : Regular n R) (j : ℕ) (x : space n) :=
  Real.exp (-roots hn hR j x)

lemma values_range (hn : 3 ≤ n) (hR : Regular n R) (j : ℕ) (x : space n) :
    values hn hR j x ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ?_)⟩
  exact (first_positive _).trans_le (eigen_ordered _ (Nat.zero_le j))

theorem smooth_power (Z : Tail.Estimates hn hR) (i k : ℕ) :
    ContDiffAt ℝ ∞ (fun x => ∑ j : Fin (gapCutoff R i), values hn hR j x ^ k) 0 := by
  by_cases hk : k = 0
  · simp only [hk,pow_zero]
    exact contDiffAt_const
  have hp : (0:ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have he : (fun x => ∑ j : Fin (gapCutoff R i), values hn hR j x ^ k) =
      fun x => finiteTrace hn hR i k x / (4 * π * k) := by
    funext x
    rw [finiteTrace,firstHeat,mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*π*k ≠ 0),
      ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    rw [values,← Real.exp_nat_mul,roots,mul_neg,neg_mul]
  rw [he]
  exact (Z.finite i k hp).contDiffAt.div_const _

end Transfer
end Polygon
