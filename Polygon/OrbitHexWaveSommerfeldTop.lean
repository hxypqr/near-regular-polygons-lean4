import Polygon.OrbitHexWaveSommerfeldCore

/-! At large imaginary heights the horizontal edge of the contour
decays uniformly along its whole length. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory
open Complex (I)

variable {ν r T : ℝ}

lemma cos_lower (x : ℝ) (hT : 0 < T) :
    (exp T - 1)/2 ≤ ‖Complex.cos (x + T*I)‖ := by
  let z := (x:ℂ) + T*I
  have h := norm_sub_norm_le (Complex.exp (-z*I)) (-Complex.exp (z*I))
  rw [norm_neg,sub_neg_eq_add,add_comm (Complex.exp _),Complex.norm_exp,Complex.norm_exp] at h
  have hp := exp_le_one_iff.mpr (neg_nonpos.mpr hT.le)
  have he : (-z*I).re = T := by simp [z]
  have hf : (z*I).re = -T := by simp [z]
  rw [he,hf] at h
  rw [Complex.cos,norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (le_trans (sub_le_sub_left hp _) h) (by norm_num)

lemma edge_bound (hν : 0 < ν) (hr : 0 < r) (hT : r < T)
    (hp : 0 < (exp T - 1)/2 - cosh r) (x : ℝ) :
    ‖quotient ν r (x + T*I)‖ ≤ 2 / ((exp T - 1)/2 - cosh r) := by
  have hz : (x:ℂ) + T*I ≠ r*I := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  rw [quotient_eq _ _ hz,norm_div]
  have ht := hr.trans hT
  have hn : ‖phase ν (x + T*I)‖ ≤ 1 := by
    rw [phase,Complex.norm_exp,exp_le_one_iff]
    simp [mul_nonneg hν.le ht.le]
  have hm : ‖(exp (-(ν*r)):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hd : (exp T - 1)/2 - cosh r ≤ ‖(cosh r:ℂ) - Complex.cos (x + T*I)‖ := by
    rw [norm_sub_rev]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [Complex.norm_real,Real.norm_of_nonneg (cosh_pos r).le]
    exact sub_le_sub (cos_lower x ht) le_rfl
  refine div_le_div₀ (by norm_num) ?_ hp hd
  exact (norm_sub_le _ _).trans (by linarith)

theorem top_limit (hν : 0 < ν) (hr : 0 < r) :
    Tendsto (fun T : ℝ => (∫ x in Ioc (0:ℝ) π, quotient ν r (x + T*I)).re)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => (exp T - 1)/2 - cosh r) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [tendsto_exp_atTop.eventually
      (eventually_ge_atTop (2*(B+cosh r)+1))] with T hT
    linarith
  let m := volume.restrict (Ioc (0:ℝ) π)
  have hu := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop ht).mul_const (m.real univ)
  rw [zero_mul] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_gt_atTop r,ht.eventually (eventually_gt_atTop (0:ℝ))] with T hT hp
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le_const
    (ae_of_all _ (edge_bound hν hr hT hp)))

end Polygon.CornerRate.Angle.Sommerfeld
