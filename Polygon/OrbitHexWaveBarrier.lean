import Polygon.OrbitHexWaveCauchy

/-! A quadratic holomorphic barrier on the upper and lower half-disks.
Exponential growth in the Fourier frequency on a fixed disk and a
uniform real-axis estimate give a uniform bound one wavelength away. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Complex Metric Set
open scoped Topology

private def wall (d : ℝ) (z : ℂ) := z*z - (2*d:ℂ)*Complex.I*z

private lemma real_wall (d : ℝ) (z : ℂ) :
    (wall d z).re = z.re^2 - z.im^2 + 2*(d*z.im) := by
  simp [wall]
  ring

private lemma half_bound {d a B : ℝ} {F : ℂ → ℂ}
    (hd : |d| = 1) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (hf : DifferentiableOn ℂ F (closedBall 0 1))
    (hg : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ B * Real.exp a)
    (hr : ∀ z ∈ closedBall (0:ℂ) 1, z.im = 0 → ‖F z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ < 1) (hi : 0 < d*z.im) :
    ‖F z‖ ≤ B * Real.exp (a*(wall d z).re) := by
  let U := ball (0:ℂ) 1 ∩ {w : ℂ | 0 < d*w.im}
  let G := fun w => F w * Complex.exp (-(a:ℂ)*wall d w)
  have hs : closure U ⊆ closedBall (0:ℂ) 1 := by
    rw [← closure_ball _ one_ne_zero]
    exact closure_mono inter_subset_left
  have hu : DiffContOnCl ℂ G U := by
    apply DifferentiableOn.diffContOnCl
    refine (hf.mono hs).mul (DifferentiableOn.cexp ?_)
    unfold wall
    fun_prop
  have hG (w : ℂ) : ‖G w‖ ≤ B ↔ ‖F w‖ ≤ B * Real.exp (a*(wall d w).re) := by
    simp only [G,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_mul,Real.exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rw [← hG]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U ⊆ ball (0:ℂ) 1 from inter_subset_left)) hu _
    (subset_closure (show z ∈ U from ⟨by simpa [mem_ball] using hz,hi⟩))
  intro w hw
  rw [hG,real_wall]
  have hw' := hs (frontier_subset_closure hw)
  have hc : Continuous (fun w : ℂ => d*w.im) := continuous_const.mul Complex.continuous_im
  have hn : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw'
  rcases frontier_inter_subset _ _ hw with hw|hw
  · have hw1 := hw.1
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hw1
    have hw2 : 0 ≤ d*w.im := closure_lt_subset_le continuous_const hc hw.2
    have hes : d*w.im = |w.im| := by
      rw [← abs_of_nonneg hw2,abs_mul,hd,one_mul]
    have hl : 1 ≤ w.re^2 - w.im^2 + 2*(d*w.im) := by
      have he := Complex.sq_norm w
      rw [hw1,Complex.normSq_apply] at he
      rw [hes]
      nlinarith [w.abs_im_le_norm,abs_nonneg w.im,sq_abs w.im]
    exact (hg w hw').trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right ha hl)) hb)
  · have hw0 : 0 = d*w.im := frontier_lt_subset_eq continuous_const hc hw.2
    have he : w.im = 0 := (mul_eq_zero.mp hw0.symm).resolve_left
      (abs_pos.mp (hd.symm ▸ one_pos))
    rw [he]
    refine (hr w hw' he).trans (le_mul_of_one_le_right hb (Real.one_le_exp ?_))
    norm_num
    positivity

theorem barrier {M m B : ℝ} {F : ℂ → ℂ}
    (hm : 1 ≤ m) (hM : 0 ≤ M) (hb : 0 ≤ B)
    (hf : DifferentiableOn ℂ F (closedBall 0 1))
    (hg : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ B * Real.exp (M*m))
    (hr : ∀ z ∈ closedBall (0:ℂ) 1, z.im = 0 → ‖F z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / (2*m)) :
    ‖F z‖ ≤ B * Real.exp (3*M) := by
  have hp : 0 < m := by linarith
  have h1 : ‖z‖ < 1 := hz.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  by_cases hi : z.im = 0
  · exact (hr z (by simpa [mem_closedBall] using h1.le) hi).trans
      (le_mul_of_one_le_right hb (Real.one_le_exp (by positivity)))
  obtain ⟨d,hd,hz'⟩ : ∃ d : ℝ, |d| = 1 ∧ 0 < d*z.im := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  refine (half_bound hd (mul_nonneg hM hp.le) hb hf hg hr h1 hz').trans ?_
  apply mul_le_mul_of_nonneg_left _ hb
  rw [Real.exp_le_exp,real_wall,mul_assoc,mul_comm 3 M]
  apply mul_le_mul_of_nonneg_left _ hM
  have hu : d*z.im ≤ ‖z‖ := by
    rw [← abs_of_pos hz',abs_mul,hd,one_mul]
    exact z.abs_im_le_norm
  have hw : z.re^2 - z.im^2 + 2*(d*z.im) ≤ 3*‖z‖ := by
    nlinarith [z.abs_re_le_norm,abs_nonneg z.re,sq_abs z.re,norm_nonneg z]
  have := (le_div_iff₀ (by positivity)).mp hz
  linarith [mul_le_mul_of_nonneg_left hw hp.le]

end Polygon.Hexagon.Packet
