import Polygon.TailPole

/-! Resolvent-square profiles are absolutely summable in the sup norm. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

variable {v : ℂ} {a : ℝ}

def envelope (a : ℝ) := 1 / (|a|/2)^2

lemma entry_bound (hv : OnRay v) (ha : a ≠ 0) (s : ℝ) :
    ‖1 / shift v a s ^ 2‖ ≤ envelope a := by
  rw [norm_div,norm_one,norm_pow]
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos (half_pos (abs_pos.mpr ha)) _)
    (pow_le_pow_left₀ (by positivity) (shift_lower hv a s) _)

def entry (hv : OnRay v) (a : ℝ) : Profile := by
  classical
  exact if ha : a ≠ 0 then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun s => 1 / shift v a s ^ 2)
      (continuous_const.div (by unfold shift; fun_prop) fun s => pow_ne_zero 2 (shift_ne hv ha s))
      (envelope a) (entry_bound hv ha)
    else 0

lemma entry_apply (hv : OnRay v) (ha : a ≠ 0) (s : ℝ) :
    entry hv a s = 1 / shift v a s ^ 2 := by
  rw [entry,dif_pos ha]
  rfl

lemma entry_norm (hv : OnRay v) (ha : a ≠ 0) : ‖entry hv a‖ ≤ envelope a := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro s
  rw [entry_apply hv ha]
  exact entry_bound hv ha s

def column (a : ℝ) : Rays := (entry lo_on a,entry hi_on a)

def resolvent (K : Body) (H : ℝ) : Rays := ∑' j, column (eigen K j - H)

theorem summable_columns (K : Body) (H : ℝ) :
    Summable (fun j => column (eigen K j - H)) := by
  have hK := spectralSlope_pos K
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left
    ((spectralSlope K / 4)^2)⁻¹
  refine Summable.of_norm_bounded_eventually h ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(eigen_diverges K).eventually (eventually_gt_atTop (2*H)),
    eventually_gt_atTop (0:ℕ)] with j hj hj'
  have hjn : 0 < (j:ℝ) := by exact_mod_cast hj'
  have hu := eigen_linear K j
  have hlow : spectralSlope K / 4 * (j:ℝ) ≤ (eigen K j-H)/2 := by
    linarith only [hu,hK,hj]
  have hp : 0 < eigen K j-H := by linarith [show 0 < spectralSlope K / 4 * (j:ℝ) by positivity]
  rw [Prod.norm_def]
  refine (max_le (entry_norm lo_on hp.ne') (entry_norm hi_on hp.ne')).trans ?_
  rw [envelope,abs_of_pos hp]
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (spectralSlope K/4*(j:ℝ))^2)
    (pow_le_pow_left₀ (by positivity) hlow _)).trans ?_
  rw [mul_pow,one_div,mul_inv,one_div]

end Polygon.Tail
