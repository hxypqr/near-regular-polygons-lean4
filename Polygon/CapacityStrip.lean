import Polygon.CapacityFold

/-! Interior bounds for normalized convex graphs of the removed strips.
On a smaller interval a local mass estimate bounds both their height
and their Lipschitz constant. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

variable {h : ℝ → ℝ} {x d a b r C : ℝ}

lemma mean_bound (hf : ConvexOn ℝ (Icc a b) h)
    (hi : IntervalIntegrable h volume a b) (hn : ∀ y ∈ Icc a b, 0 ≤ h y)
    (hd : 0 < d) (h₁ : a ≤ x-d) (h₂ : x+d ≤ b) :
    2*d*h x ≤ ∫ y in a..b, h y := by
  have hm {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
      IntervalIntegrable h volume u v :=
    hi.mono_set (by
      rw [uIcc_of_le huv,uIcc_of_le (hau.trans (huv.trans hvb))]
      exact Icc_subset_Icc hau hvb)
  have hl := hm h₁ (show x-d ≤ x by linarith) (by linarith)
  have hr := hm (show a ≤ x by linarith) (show x ≤ x+d by linarith) h₂
  have ht : IntervalIntegrable (fun u => h (2*x-u)) volume x (x+d) := by
    simpa only [show 2*x-x = x by ring,show 2*x-(x-d) = x+d by ring]
      using (hl.comp_sub_left (2*x)).symm
  have hp : (∫ _ in x..x+d, 2*h x) ≤ ∫ u in x..x+d, h (2*x-u) + h u := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (ht.add hr)
    intro u hu
    obtain ⟨hl',hr'⟩ := hu
    have hh := hf.2 (x := 2*x-u) (y := u) ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,show 1/2*(2*x-u)+1/2*u = x by ring] at hh
    linarith
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add ht hr,
    intervalIntegral.integral_comp_sub_left,show 2*x-(x+d) = x-d by ring,
    show 2*x-x = x by ring,intervalIntegral.integral_add_adjacent_intervals hl hr] at hp
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hn y (Ioc_subset_Icc_self hy)
  refine le_trans ?_ (intervalIntegral.integral_mono_interval h₁ (by linarith) h₂ hn' hi)
  rw [show (x+d-x)*(2*h x) = 2*d*h x by ring] at hp
  exact hp

structure Strip (h : ℝ → ℝ) (r C : ℝ) : Prop where
  convex : ConvexOn ℝ (Icc (edge-r) (edge+r)) h
  nonneg : ∀ y ∈ Icc (edge-r) (edge+r), 0 ≤ h y
  integrable : IntervalIntegrable h volume (edge-r) (edge+r)
  bound : (∫ y in edge-r..edge+r, h y) ≤ C

lemma Strip.abs_bound (H : Strip h r C) (hd : 0 < d) (hx : dist x edge < r-d) :
    |h x| ≤ C/(2*d) := by
  rw [Real.dist_eq,abs_lt] at hx
  have hm : x ∈ Icc (edge-r) (edge+r) := ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg (H.nonneg x hm),le_div_iff₀' (by positivity)]
  exact (mean_bound H.convex H.integrable H.nonneg hd (by linarith) (by linarith)).trans H.bound

lemma Strip.lipschitz (H : Strip h r C) (hd : 0 < d) :
    LipschitzOnWith (2*(C/(2*d))/d).toNNReal h (ball edge (r-d-d)) := by
  have hc : ConvexOn ℝ (ball edge (r-d)) h := by
    refine H.convex.subset ?_ (convex_ball ..)
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))
  exact hc.lipschitzOnWith_of_abs_le hd (fun _ hx => H.abs_bound hd hx)

structure Graph (F : ℕ → ℝ → ℝ) : Prop where
  mass : ∀ r, 0 < r → r < edge → ∃ C : ℝ, ∀ᶠ i in atTop, Strip (F i) r C
  contact : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 edge) ∧ ∀ᶠ i in atTop, F i (t i) = 0

end Polygon.Capacity.Side
