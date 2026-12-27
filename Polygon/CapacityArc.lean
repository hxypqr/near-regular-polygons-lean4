import Polygon.CapacitySine

/-! Coefficients are obtained from L¹ convergence of the sine expansion
on the arc. No interchange of infinite sums and integrals is needed. -/
noncomputable section
namespace Polygon.Capacity.Arc
open Real Filter MeasureTheory Finset
open scoped Topology

def sineSum (a : ℕ → ℝ) (N : ℕ) (t : ℝ) := ∑ j ∈ range N, a j * basis j t
def moment (f : ℝ → ℝ) (n : ℕ) := ∫ t in (0:ℝ)..π, f t * basis n t

lemma sineSum_continuous (a : ℕ → ℝ) (N : ℕ) : Continuous (sineSum a N) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_basis j))

lemma sineSum_moment (a : ℕ → ℝ) {N n : ℕ} (hn : n < N) :
    moment (sineSum a N) n = a n * (π/2) := by
  have hi (j : ℕ) : IntervalIntegrable (fun t => a j * basis j t * basis n t) volume 0 π :=
    ((continuous_const.mul (continuous_basis j)).mul (continuous_basis n)).intervalIntegrable _ _
  unfold moment sineSum
  simp_rw [sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul,orthogonal]
  simp [hn]

lemma moment_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    |moment f n - moment g n| ≤ ∫ t in (0:ℝ)..π, |f t - g t| := by
  have hb := continuous_basis n
  unfold moment
  rw [← intervalIntegral.integral_sub (f := fun t => f t * basis n t) (g := fun t => g t * basis n t)
    ((hf.mul hb).intervalIntegrable _ _)
    ((hg.mul hb).intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans
    (intervalIntegral.integral_mono_on pi_pos.le
      (((hf.mul hb).sub (hg.mul hb)).abs.intervalIntegrable _ _)
      ((hf.sub hg).abs.intervalIntegrable _ _) ?_)
  intro t _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

def Matches (a : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Tendsto (fun N => ∫ t in (0:ℝ)..π, |sineSum a N t - f t|) atTop (𝓝 0)

theorem Matches.coefficient {a : ℕ → ℝ} {f : ℝ → ℝ} (h : Matches a f) (n : ℕ) :
    moment f n = a n * (π/2) := by
  have h₁ : Tendsto (fun N => moment (sineSum a N) n) atTop (𝓝 (moment f n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun N => (Real.norm_eq_abs _).trans_le (moment_close (sineSum_continuous a N) h.1 n)) h.2
  apply tendsto_nhds_unique h₁
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop n] with N hN
  exact (sineSum_moment a hN).symm

lemma moment_bound {f : ℝ → ℝ} {M : ℝ} (h : ∀ t ∈ Set.Icc 0 π, |f t| ≤ M) (n : ℕ) :
    |moment f n| ≤ M*π := by
  rw [← Real.norm_eq_abs,moment]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq (by
    rw [sub_zero,abs_of_pos pi_pos])
  intro t ht
  rw [Set.uIoc_of_le pi_pos.le] at ht
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    (h t ⟨ht.1.le,ht.2⟩)

lemma moment_pos {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π)
    (hd : 0 < δ) : 0 < δ * ∫ t in a..b, sin t :=
  mul_pos hd (intervalIntegral.integral_pos hab continuous_sin.continuousOn
    (fun _ ht => (sin_pos_of_pos_of_lt_pi (ha.trans ht.1) (ht.2.trans_lt hb)).le)
    ⟨a,⟨le_rfl,hab.le⟩,sin_pos_of_pos_of_lt_pi ha (hab.trans hb)⟩)

lemma moment_lower {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t ∈ Set.Icc 0 π, 0 ≤ f t)
    {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π)
    (hd : ∀ t ∈ Set.Icc a b, δ ≤ f t) :
    δ * (∫ t in a..b, sin t) ≤ moment f 0 := by
  have hi := hf.mul continuous_sin
  simp only [moment,basis,zero_add,Nat.cast_one,one_mul]
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hab.le
    ((continuous_const.mul continuous_sin).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) (fun t ht => mul_le_mul_of_nonneg_right (hd t ht)
      (sin_nonneg_of_nonneg_of_le_pi (ha.le.trans ht.1) (ht.2.trans hb.le)))).trans ?_
  refine intervalIntegral.integral_mono_interval ha.le hab.le hb.le ?_
    (hi.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (h t ⟨ht.1.le,ht.2⟩) (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)

end Polygon.Capacity.Arc
