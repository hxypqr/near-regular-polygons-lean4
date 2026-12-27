import Polygon.Basic

/-! # Summing the Gaussian estimate at a Lebesgue point

The squared radius of the j-th ball cancels the heat scaling.
A quadratic times a geometric sequence controls the resulting sum
independently of time. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Filter Topology Real

def weight (j : ℕ) := exp (-(j:ℝ)^2) * ((j:ℝ)+1)^2 / π

lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity

lemma weight_summable : Summable weight := by
  let z := exp (-1)
  have hz : ‖z‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.mpr (by norm_num)
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 2 hz).add
    (summable_geometric_of_norm_lt_one hz)).mul_left (2/π)
  apply Summable.of_nonneg_of_le weight_nonneg _ h
  intro j
  change _ ≤ 2/π * ((j:ℝ)^2 * z^j + z^j)
  have he : exp (-(j:ℝ)^2) ≤ z^j := by
    unfold z
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    have ht : (j:ℝ) ≤ (j:ℝ)^2 := by
      exact_mod_cast (show j ≤ j^2 by nlinarith)
    linarith
  unfold weight
  rw [div_le_iff₀ pi_pos]
  calc
    _ ≤ z^j * (2*((j:ℝ)^2+1)) := mul_le_mul he (by nlinarith [sq_nonneg ((j:ℝ)-1)])
      (by positivity) (by unfold z;positivity)
    _ = _ := by field_simp

def layer (m : ℝ → ℝ) (t : ℝ) (j : ℕ) :=
  exp (-(j:ℝ)^2) / (4*π*t) * m (((j:ℝ)+1)*√(4*t))

lemma layer_eq {t : ℝ} (ht : 0 < t) (m : ℝ → ℝ) (j : ℕ) :
    layer m t j = weight j *
      (m (((j:ℝ)+1)*√(4*t)) / (((j:ℝ)+1)*√(4*t))^2) := by
  unfold layer weight
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma layers {m : ℝ → ℝ} {C : ℝ}
    (hm : ∀ r, 0 ≤ m r) (hb : ∀ r : ℝ, 0 < r → m r ≤ C * r^2)
    (hl : Tendsto (fun r => m r / r^2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∀ t : ℝ, 0 < t → Summable (layer m t)) ∧
      Tendsto (fun t => ∑' j, layer m t j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h (t : ℝ) (ht : 0 < t) (j : ℕ) : ‖layer m t j‖ ≤ weight j * C := by
    rw [layer_eq ht,Real.norm_of_nonneg (mul_nonneg (weight_nonneg _) (div_nonneg (hm _) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
        (hb _ (by positivity))) (weight_nonneg _)
  have hs := weight_summable.mul_right C
  refine ⟨fun t ht => Summable.of_norm_bounded hs (h t ht),?_⟩
  have ha (j : ℕ) : Tendsto (fun t => layer m t j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun t => ((j:ℝ)+1)*√(4*t)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => ((j:ℝ)+1)*√(4*t)) by fun_prop).continuousWithinAt
          (s:=Set.Ioi 0) (x:=0)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact show (0:ℝ) < _ by positivity
    have hp := (hl.comp ht).const_mul (weight j)
    rw [mul_zero] at hp
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with t (h' : 0 < t)
    exact (layer_eq h' m j).symm
  have hh := tendsto_tsum_of_dominated_convergence (f:=layer m) (g:=fun _ => 0) hs ha
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, ‖layer m t j‖ ≤ weight j * C from
      by filter_upwards [self_mem_nhdsWithin] with t ht using h t ht)
  simpa using hh

end Polygon.CornerRate.Kernel
