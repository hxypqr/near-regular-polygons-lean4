import Polygon.OrbitSmoothLocal
import Polygon.OrbitSmoothRoots
import Polygon.OrbitSmoothSum

/-! # Smoothness of compactly supported spectral tests

This uses only the analyticity of finite heat sums at integer times.
It covers repeated eigenvalues and arbitrary smooth scalar multipliers
which vanish above a finite threshold. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Metric OrbitMark OrbitFactor Tail
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

theorem smooth_finite (Z : Tail.Estimates hn hR) (i : ℕ)
    {f : ℝ → ℝ} (hf : ∀ y > 0, ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun x => ∑ j ∈ range (gapCutoff R i), f (roots hn hR j x)) 0 := by
  let m := gapCutoff R i
  letI : Nonempty (Fin m) := ⟨⟨0,Nat.succ_pos _⟩⟩
  let z (j : Fin m) := values hn hR j
  have hz : ∀ᶠ x in 𝓝 (0:space n), ∀ j, ContinuousAt (z j) x := by
    filter_upwards [continuous_roots hn hR] with x hx j
    exact Real.continuous_exp.continuousAt.comp (hx j).neg
  obtain ⟨g,hg,he⟩ := Newton.localize hf (fun j => z j 0) (fun j => values_range _ _ _ _)
  have ha := Newton.smooth_sum z hz (smooth_power Z i) hg
  apply ha.congr_of_eventuallyEq
  have hb : ∀ᶠ x in 𝓝 (0:space n), ∀ j, g (z j x) = f (-log (z j x)) :=
    eventually_all.mpr fun j => (hz.self_of_nhds j).eventually (he j)
  filter_upwards [hb] with x hx
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [hx]
  simp only [z,values,log_exp,neg_neg]

theorem smooth_test (Z : Tail.Estimates hn hR)
    {f : ℝ → ℝ} (hf : ∀ y > 0, ContDiffAt ℝ ∞ f y) {c : ℝ} (hc : ∀ y > c, f y = 0) :
    ContDiffAt ℝ ∞ (fun x => ∑' j, f (roots hn hR j x)) 0 := by
  obtain ⟨i,hi⟩ := ((gapHeight_cofinal R).eventually (eventually_gt_atTop c)).exists
  apply (smooth_finite Z i hf).congr_of_eventuallyEq
  filter_upwards [Tail.count hn hR i] with x hg
  apply tsum_eq_sum
  intro j hj
  exact hc _ (hi.trans ((hg j).mpr (le_of_not_gt (mt mem_range.mpr hj))))

theorem Cutoff.smooth_trace (C : Cutoff) (Z : Tail.Estimates hn hR)
    (r d : ℕ) (L amp phase : ℝ) {h : ℝ} (hh : 0 < h) :
    ContDiffAt ℝ ∞ (C.trace hn hR r d L amp phase h) 0 := by
  obtain ⟨c,hc⟩ := C.high r d L amp phase hh
  have hs := smooth_test Z (fun _ hy => C.smooth_multiplier r d L amp phase hh hy) hc
  have h₁ : ContDiffAt ℝ ∞ (fun x : space n => h • x) 0 := by fun_prop
  exact ContDiffAt.comp _ (by rw [smul_zero];exact hs) h₁

end Transfer
end Polygon
