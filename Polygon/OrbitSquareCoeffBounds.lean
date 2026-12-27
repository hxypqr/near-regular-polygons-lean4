import Polygon.OrbitSquareCoeffRem

/-! # Uniform estimates on the closed square -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Physical Filter Topology Set

def Uniform (R : Body) (f : ℝ → Plane → ℝ) :=
  (∀ t, Continuous (f t)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ R.pts, |f t p| ≤ C

theorem uniform_of_continuous (R : Body) (f : ℝ → Plane → ℝ)
    (hf : Continuous (fun p : ℝ × Plane => f p.1 p.2)) : Uniform R f := by
  obtain ⟨C,hc⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1) |>.prod R.compact).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨fun t => hf.comp (continuous_const.prodMk continuous_id),
    max 0 C,le_max_left ..,?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with t ht p hp
  rw [← Real.norm_eq_abs]
  exact (hc (t,p) ⟨ht,hp⟩).trans (le_max_right ..)

@[fun_prop] lemma ax1_cont : Continuous axis₁ := axis₁.continuous_of_finiteDimensional
@[fun_prop] lemma ax2_cont : Continuous axis₂ := axis₂.continuous_of_finiteDimensional

lemma uniform_d (R : Body) (x : Params) : Uniform R (dRem x) := by
  apply uniform_of_continuous
  unfold dRem j₁ j₃ jac1 jac3
  fun_prop

lemma uniform_m (R : Body) (x : Params) (Λ : ℝ) : Uniform R (mRem x Λ) := by
  apply uniform_of_continuous
  unfold mRem j₃ jac3
  fun_prop

lemma uniform_rem (R : Body) (x : Params) (a f : ℝ) {b c e : Plane → ℝ}
    (hb : Continuous b) (hc : Continuous c) (he : Continuous e) :
    Uniform R (rem x a b c e f) := by
  apply uniform_of_continuous
  simp only [rem,det_rem]
  apply Continuous.div
  · unfold remPoly j₁ j₃ jac1 jac3
    fun_prop
  · unfold dRem j₁ j₃ jac1 jac3
    fun_prop
  · intro t
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left ..))

lemma uniform_x (R : Body) (x : Params) : Uniform R (rx x) := by
  apply uniform_rem
  · unfold xx₁; fun_prop
  · unfold xx₂ wt wgt; fun_prop
  · unfold xx₃; fun_prop

lemma uniform_y (R : Body) (x : Params) : Uniform R (ry x) := by
  apply uniform_rem
  · unfold yy₁; fun_prop
  · unfold yy₂ wt wgt; fun_prop
  · unfold yy₃; fun_prop

lemma uniform_z (R : Body) (x : Params) : Uniform R (rz x) := by
  apply uniform_rem
  · unfold xy₁; fun_prop
  · unfold xy₂ wt wgt; fun_prop
  · unfold xy₃; fun_prop

lemma half (R : Body) (x : Params) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ R.pts, 1/2 ≤ detPoly x p t := by
  obtain ⟨M,_,h⟩ := (uniform_d R x).2
  have ht : Tendsto (fun t : ℝ => |t| * M) (𝓝 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.mul_const M)
  filter_upwards [h,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t h₁ h₂ p hp
  have hb : |t*dRem x t p| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h₁ p hp) (abs_nonneg t)).trans h₂
  rw [det_rem]
  linarith [(abs_le.mp hb).1]

end Polygon.OrbitFactor.Quad.Weighted
