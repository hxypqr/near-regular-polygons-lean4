import Polygon.CapacitySubseq

/-! Continuous localized tests determine all half-open interval masses
without assuming the absence of atoms at interior points. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter
open scoped Topology

variable {a b c d : ℝ}

def ramp (c d : ℝ) (j : ℕ) (x : ℝ) :=
  min 1 (max 0 ((x-c)/tol j)) * min 1 (max 0 (1-(x-d)/tol j))

lemma ramp_cont (c d : ℝ) (j : ℕ) : Continuous (ramp c d j) := by
  unfold ramp
  fun_prop

lemma ramp_bounds (c d : ℝ) (j : ℕ) (x : ℝ) : ramp c d j x ∈ Icc (0:ℝ) 1 := by
  have h : ∀ r : ℝ, 0 ≤ min 1 (max 0 r) :=
    fun _ => le_min zero_le_one (le_max_left ..)
  exact ⟨mul_nonneg (h _) (h _),mul_le_one₀ (min_le_left ..) (h _) (min_le_left ..)⟩

lemma ramp_left {x : ℝ} (hx : x ≤ c) (d : ℝ) (j : ℕ) : ramp c d j x = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (tol_pos j).le),
    min_eq_right zero_le_one,zero_mul]

lemma ramp_right {x : ℝ} {j : ℕ} (hx : d+tol j ≤ x) (c : ℝ) : ramp c d j x = 0 := by
  have h : 1 ≤ (x-d)/tol j := (le_div_iff₀ (tol_pos j)).mpr (by linarith)
  rw [ramp,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one,mul_zero]

lemma ramp_support (ha : a < c) (hb : d < b) :
    ∀ᶠ j in atTop, ∀ x ∉ Ioo a b, ramp c d j x = 0 := by
  have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hb)] with j hj
  intro x hx
  by_cases h : x ≤ c
  · exact ramp_left h _ _
  exact ramp_right (by by_contra! he; exact hx ⟨by linarith,by linarith⟩) _

lemma ramp_eventually (c d x : ℝ) :
    ∀ᶠ j in atTop, ramp c d j x = if x ∈ Ioc c d then 1 else 0 := by
  have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases h : x ≤ c
  · exact Eventually.of_forall fun j =>
      (ramp_left h d j).trans (if_neg (fun h' : x ∈ Ioc c d => h'.1.not_ge h)).symm
  by_cases h' : x ≤ d
  · filter_upwards [ht.eventually_lt_const (sub_pos.mpr (not_le.mp h))] with j hj
    have h₁ : 1 ≤ (x-c)/tol j := (le_div_iff₀ (tol_pos j)).mpr (by linarith)
    have h₂ : 1 ≤ 1-(x-d)/tol j := by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (tol_pos j).le]
    rw [if_pos (show x ∈ Ioc c d from ⟨not_le.mp h,h'⟩),ramp,
      min_eq_left (h₁.trans (le_max_right ..)),min_eq_left (h₂.trans (le_max_right ..)),one_mul]
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr (not_le.mp h'))] with j hj
  rw [if_neg (fun he : x ∈ Ioc c d => h' he.2)]
  exact ramp_right (by linarith) _

theorem ramp_integrals (μ : Measure ℝ) {w : ℝ → ℝ} (hw : Integrable w μ) (c d : ℝ) :
    Tendsto (fun j => ∫ x, (ramp c d j x)^2 * w x ∂μ) atTop
      (𝓝 (∫ x in Ioc c d, w x ∂μ)) := by
  rw [← integral_indicator measurableSet_Ioc]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
    (fun j => (((ramp_cont c d j).pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable)) hw.norm ?_ ?_
  · intro j
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    have hx := ramp_bounds c d j x
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [ramp_eventually c d x] with j hj
  rw [hj]
  by_cases hx : x ∈ Ioc c d <;> simp [hx]

end Polygon.Capacity.Side
