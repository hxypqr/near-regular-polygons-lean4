import Polygon.GapCut

/-! Exponential decay on separated spectral levels dominates the
Cauchy loss from a polynomially shrinking disk. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Real

lemma gapHeight_pos (K : Body) (i : ℕ) : 0 < gapHeight K i :=
  add_pos_of_nonneg_of_pos (eigen_nonneg _ _) (gapRadius_pos _)

def majorant (t b H : ℝ) := b * (1+H)^2 * exp (-H*t)
def window (c H : ℝ) := c / (1+H)

theorem decay {t : ℝ} (ht : 0 < t) (b c : ℝ) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x => majorant t b x / (window c x)^k) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => 1+x) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have hh := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2+k)).comp (hs.const_mul_atTop ht)
  have h := hh.const_mul (b * exp t / (t^(2+k) * c^k))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,majorant,window,mul_pow,pow_add,div_pow]
  rw [show -(t*(1+x)) = -t + -x*t by ring,exp_add,exp_neg t]
  field_simp

theorem vanish {K : Body} {t b c : ℝ} (ht : 0 < t) (hc : 0 < c)
    {v : ℕ → ℝ} {v₀ : ℝ} (k : ℕ)
    (h : ∀ᶠ i in atTop, |v₀ - v i| ≤
      majorant t b (gapHeight K i) / (window c (gapHeight K i))^k) :
    Tendsto v atTop (𝓝 v₀) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((decay ht b c hc k).comp (gapHeight_cofinal K))
    (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [h] with i hi
  rwa [dist_comm,Real.dist_eq]

end Polygon.Tail
