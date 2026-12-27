import Polygon.WaveTrial

/-! A fourth-order Peano estimate for arbitrary rays with varying
velocity at the origin. Apply the scalar Lagrange theorem at order
three on each line, then subtract the fourth homogeneous part. -/

noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology Set Wave
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

private lemma fourth_line {y : E} {r : ℝ}
    (hf : ContDiffAt ℝ (4:ℕ) f (line y r)) :
    iteratedDeriv 4 (f ∘ line y) r =
    iteratedFDeriv ℝ 4 f (r • y) (fun _ => y) := by
  obtain ⟨s,hs,hF⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,ho,h₀⟩ := mem_nhds_iff.mp hs
  have hu := ho.preimage (line y).continuous
  have hl := (line y).iteratedFDerivWithin_comp_right
    (hF.mono ht) ho.uniqueDiffOn hu.uniqueDiffOn h₀ (i:=4) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn
    (hf.comp _ (line y).contDiff.contDiffAt) h₀,
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hf h₀] at hl
  rw [iteratedDeriv_eq_iteratedFDeriv, hl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [line_apply]

private lemma cubic_line (hf : ContDiffAt ℝ (4:ℕ) f 0) (y : E) :
    taylorWithinEval (f ∘ line y) 3 (Icc 0 1) 0 1 = jet 3 f y := by
  rw [← expansion_coeff, expansion, jet, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hk : j ≤ 4 := (Finset.mem_range.mp hj).le
  rw [one_pow, mul_one, coeff_line (hf.of_le (by exact_mod_cast hk))]

lemma jet_remainder (hf : ContDiffAt ℝ (4:ℕ) f 0) :
    ∀ᶠ y in 𝓝 (0:E), ∃ r ∈ Ioo (0:ℝ) 1,
      f y - jet 4 f y =
        (iteratedFDeriv ℝ 4 f (r • y) - iteratedFDeriv ℝ 4 f 0)
          (fun _ => y) / (Nat.factorial 4:ℝ) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  filter_upwards [Metric.ball_mem_nhds (0:E) hε] with y hy
  have hd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ (4:ℕ) f (line y r) := by
    apply hsub
    rw [line_apply, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) hr.2).trans_lt
      (by simpa [Metric.mem_ball] using hy)
  have hc : ContDiffOn ℝ (↑(3:ℕ)+1) (f ∘ line y) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun r hr => ((hd r hr).comp _ (line y).contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨r,hr,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=3) (zero_ne_one : (0:ℝ) ≠ 1) hc
  rw [uIoo_of_lt zero_lt_one] at hr
  refine ⟨r,hr,?_⟩
  rw [uIcc_of_le zero_le_one, cubic_line hf, fourth_line (hd r (Ioo_subset_Icc_self hr)),
    Function.comp_apply, line_apply, one_smul, sub_zero, one_pow, mul_one] at he
  have hjet : jet 4 f y = jet 3 f y + part f 4 y := by
    rw [jet, Finset.sum_range_succ, Pi.add_apply]
    rfl
  rw [hjet, ← sub_sub, he, part, _root_.sub_apply, sub_div]


/-- The direction is allowed to depend on the scale. Only continuity
of this direction at zero is needed. -/
theorem velocity_limit (hf : ContDiffAt ℝ (4:ℕ) f 0)
    {v : ℝ → E} (hv : ContinuousAt v 0) :
    Tendsto (fun t : ℝ => (f (t • v t) - jet 4 f (t • v t)) / t^4)
      (𝓝[≠] 0) (𝓝 0) := by
  classical
  let F := iteratedFDeriv ℝ 4 f
  let P (t r : ℝ) := r ∈ Ioo (0:ℝ) 1 ∧
    f (t • v t) - jet 4 f (t • v t) =
      (F (r • (t • v t)) - F 0) (fun _ => t • v t) / (Nat.factorial 4:ℝ)
  let r (t : ℝ) := if h : ∃ r, P t r then h.choose else 0
  have hy : Tendsto (fun t : ℝ => t • v t) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [id_eq, zero_smul] using
      (tendsto_id.smul hv.tendsto).mono_left (show (𝓝[≠] (0:ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hr : ∀ᶠ t in 𝓝[≠] (0:ℝ), P t (r t) := by
    filter_upwards [hy.eventually (jet_remainder hf)] with t ht
    have hs : ∃ x, P t x := ht
    dsimp only [r]
    rw [dif_pos hs]
    exact hs.choose_spec
  have ht : Tendsto (fun t => r t • (t • v t)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun t => ‖t • v t‖) (𝓝[≠] (0:ℝ)) (𝓝 0)
      by simpa using hy.norm)
    filter_upwards [hr] with t h
    rw [norm_smul,Real.norm_of_nonneg h.1.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) h.1.2.le
  have hF : ContinuousAt F 0 := hf.continuousAt_iteratedFDeriv le_rfl
  have hlim := (((hF.tendsto.comp ht).sub_const (F 0)).norm.mul
    ((hv.tendsto.mono_left nhdsWithin_le_nhds).norm.pow 4)).div_const (Nat.factorial 4:ℝ)
  rw [sub_self, norm_zero, zero_mul, zero_div] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hr, self_mem_nhdsWithin] with t h (ht : t ≠ 0)
  let A := F (r t • (t • v t)) - F 0
  have he : A (fun _ => t • v t) = t^4 * A (fun _ => v t) := by
    simpa using A.map_smul_univ (fun _ => t) (fun _ => v t)
  have hh : ‖A (fun _ => v t)‖ ≤ ‖A‖ * ‖v t‖ ^ 4 := by
    simpa using A.le_opNorm (fun _ => v t)
  have heq : (t^4 * A (fun _ => v t) / (Nat.factorial 4:ℝ)) / t^4 =
      A (fun _ => v t) / (Nat.factorial 4:ℝ) := by field_simp
  rw [h.2, he, heq, norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ Nat.factorial 4)]
  exact div_le_div_of_nonneg_right hh (by positivity)

end Polygon.OrbitFactor.Quad.Weighted
