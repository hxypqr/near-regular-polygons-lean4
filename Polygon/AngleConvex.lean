import Polygon.AngleFraction

/-! The angle transform on the closed half-line. A partial fraction proof
of strict convexity avoids differentiating an infinite series. -/

noncomputable section
namespace Polygon.Angles
open Real Set Filter
open scoped Topology

def theta (x : ℝ) : ℝ := π/2 * (1-1/x)

lemma theta_bounds {x : ℝ} (hx : 1 ≤ x) : 0 ≤ theta x ∧ theta x < π/2 := by
  have hp : 0 < x := by linarith
  unfold theta
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hp).mpr hx)),
    mul_lt_of_lt_one_right (by positivity) (sub_lt_self _ (by positivity))⟩

lemma theta_pos {x : ℝ} (hx : 1 < x) : 0 < theta x :=
  mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by linarith : 0 < x)).mpr hx))

lemma G_tan {x : ℝ} (hx : 1 < x) :
    G x = Real.tan (theta x)/(1-1/x) := by
  rw [G,if_neg hx.ne',show theta x = π/2-π/(2*x) by unfold theta; ring,
      Real.tan_pi_div_two_sub, Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos, inv_div]

lemma G_sinc {x : ℝ} (hx : 1 ≤ x) :
    G x = π/2 * Real.sinc (theta x) / Real.cos (theta x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [G, theta]
  rw [G_tan h, Real.sinc_of_ne_zero (theta_pos h).ne', Real.tan_eq_sin_div_cos]
  unfold theta
  simp only [div_eq_mul_inv,mul_inv]
  have : π/2 ≠ 0 := by positivity
  field_simp

lemma continuousOn_G : ContinuousOn G (Ici 1) := by
  have ht : ContinuousOn theta (Ici 1) := by
    unfold theta
    exact continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)))
  have hc : ∀ x ∈ Ici 1, Real.cos (theta x) ≠ 0 := by
    intro x hx
    have hh := theta_bounds hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hh.2⟩).ne'
  apply ContinuousOn.congr (((continuousOn_const (c:=π/2)).mul
    (Real.continuous_sinc.comp_continuousOn ht)).div (Real.continuous_cos.comp_continuousOn ht) hc)
  exact fun _ hx => G_sinc hx

lemma frac_pos (n : ℕ) : 0 < frac n 1 :=
  div_pos (by norm_num) (denom_pos (pole_le n) le_rfl)

lemma kernel_bounds {d x : ℝ} (hd : 4 ≤ d) (hx : 1 ≤ x) :
    0 < kernel d x ∧ kernel d x ≤ 1 := by
  have h := denom_pos hd hx
  refine ⟨div_pos (by linarith) h, (div_le_one h).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg x)]

lemma term_pos (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 < term n x :=
  mul_pos (frac_pos n) (add_pos (by linarith) (kernel_bounds (pole_le n) hx).1)

lemma term_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : term n x ≤ (x+2) * frac n 1 := by
  rw [term, mul_comm (x+2)]
  exact mul_le_mul_of_nonneg_left (by linarith [(kernel_bounds (pole_le n) hx).2])
    (frac_pos n).le


lemma term_sum_one : HasSum (fun n => term n 1) (π * G 1) := by
  have h₁ : ∀ n, ContinuousOn (term n) (Icc 1 2) := by
    intro n
    unfold term kernel
    exact continuousOn_const.mul ((continuousOn_id.add continuousOn_const).add
      ((continuousOn_id.add continuousOn_const).div
        ((continuousOn_const.mul (continuousOn_id.pow 2)).sub continuousOn_const)
        fun x hx => (denom_pos (pole_le n) hx.1).ne'))
  have h₂ : ∀ n, ∀ x ∈ Icc (1:ℝ) 2, ‖term n x‖ ≤ 4 * frac n 1 := by
    intro n x hx
    rw [Real.norm_of_nonneg (term_pos n hx.1).le]
    exact (term_le n hx.1).trans (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (frac_pos n).le)
  have ht := continuousOn_tsum h₁ (frac_one.summable.mul_left 4) h₂
  have ht' := (ht 1 (by simp)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (by norm_num : (1:ℝ) < 2)))
  have hg := ((continuousOn_G 1 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto.const_mul π
  have heq : (fun x => ∑' n, term n x) =ᶠ[𝓝[>] 1] fun x => π * G x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (term_sum_gt hx).tsum_eq
  have h := tendsto_nhds_unique (ht'.congr' heq) hg
  have hs : Summable (fun n => term n 1) :=
    Summable.of_nonneg_of_le (fun n => (term_pos n le_rfl).le)
      (fun n => term_le n le_rfl) (frac_one.summable.mul_left (1+2))
  rw [← h]
  exact hs.hasSum

lemma term_sum {x : ℝ} (hx : 1 ≤ x) : HasSum (fun n => term n x) (π * G x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    exact term_sum_one
  exact term_sum_gt h

private lemma kernel_secant {d x y : ℝ} (hd : 4 ≤ d) (hx : 1 ≤ x) (hxy : x < y) :
    (kernel d y - kernel d x)/(y-x) =
      -(d*(x*y+x+y)+1) / ((d*y^2-1)*(d*x^2-1)) := by
  have h₁ := denom_pos hd hx
  have h₂ := denom_pos hd (hx.trans hxy.le)
  have h₃ := sub_pos.mpr hxy
  rw [kernel,kernel,div_sub_div _ _ h₂.ne' h₁.ne',div_div,div_eq_div_iff]
  · ring
  all_goals positivity

/-- Strict convexity of the non-affine part of each summand. -/
theorem strictConvexOn_kernel {d : ℝ} (hd : 4 ≤ d) :
    StrictConvexOn ℝ (Ici 1) (kernel d) := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ici _)
  intro x y z hx hz hxy hyz
  have hy : 1 ≤ y := le_trans hx hxy.le
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy' : 0 < y := hx'.trans hxy
  have hz' : 0 < z := hy'.trans hyz
  have hd' : 0 < d := by linarith
  have h₁ := denom_pos hd hx
  have h₂ := denom_pos hd hy
  have h₃ := denom_pos hd hz
  have h₄ := sub_pos.mpr hxy
  have h₅ := sub_pos.mpr hyz
  have h₆ := sub_pos.mpr (hxy.trans hyz)
  rw [← sub_pos]
  have heq :
      (kernel d z-kernel d y)/(z-y) - (kernel d y-kernel d x)/(y-x) =
        (z-x)*d*(d*(x*z*(y+1)+y*(x+z))+(y+1)+(z+x)) /
          ((d*x^2-1)*(d*y^2-1)*(d*z^2-1)) := by
    rw [kernel_secant hd hy hyz,kernel_secant hd hx hxy,
      div_sub_div _ _ (mul_pos h₃ h₂).ne' (mul_pos h₂ h₁).ne',
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [heq]
  positivity

theorem strictConvexOn_term (n : ℕ) :
    StrictConvexOn ℝ (Ici 1) (term n) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hne a b ha hb hab
  have h := (strictConvexOn_kernel (pole_le n)).2 hx hy hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [term,term,term,mul_left_comm a (frac n 1),mul_left_comm b (frac n 1),← mul_add]
  apply mul_lt_mul_of_pos_left _ (frac_pos n)
  linarith

/-- Strict convexity on the full domain, including its endpoint. -/
theorem strictConvexOn_G : StrictConvexOn ℝ (Ici 1) G := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hne a b ha hb hab
  have hz : 1 ≤ a*x + b*y :=
    (convex_Ici (𝕜:=ℝ) (1:ℝ)) hx hy ha.le hb.le hab
  have h : ∀ n, term n (a*x+b*y) < a*term n x + b*term n y :=
    fun n => (strictConvexOn_term n).2 hx hy hne ha hb hab
  have hh := hasSum_lt (fun n => (h n).le) (h 0)
    (term_sum hz) (((term_sum hx).mul_left a).add ((term_sum hy).mul_left b))
  simp only [smul_eq_mul]
  apply (mul_lt_mul_iff_right₀ Real.pi_pos).mp
  linarith

@[simp] lemma G_one : G 1 = π/2 := by simp [G]

lemma G_one_lt {x : ℝ} (hx : 1 < x) : G 1 < G x := by
  rw [G_one, G_tan hx]
  have h : 0 < 1-1/x := sub_pos.mpr ((div_lt_one (by linarith : 0 < x)).mpr hx)
  exact (lt_div_iff₀ h).mpr (Real.lt_tan (theta_pos hx) (theta_bounds hx.le).2)

theorem strictMonoOn_G : StrictMonoOn G (Ici 1) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with h|h
  · subst x
    exact G_one_lt hxy
  have h₁ := strictConvexOn_G.slope_strict_mono_adjacent (mem_Ici.mpr le_rfl) hy h hxy
  have h₂ := (div_pos (sub_pos.mpr (G_one_lt h)) (sub_pos.mpr h)).trans h₁
  exact sub_pos.mp ((lt_div_iff₀ (sub_pos.mpr hxy)).mp h₂ |>.trans_eq' (zero_mul _))

theorem G_upper {x : ℝ} (hx : 1 ≤ x) : G x ≤ (2/π) * (x+2) := by
  have h := hasSum_le (fun n => term_le n hx) (term_sum hx) (frac_one.mul_left (x+2))
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith

theorem G_pos {x : ℝ} (hx : 1 ≤ x) : 0 < G x := by
  have h := strictMonoOn_G.monotoneOn (mem_Ici.mpr le_rfl) hx hx
  rw [G_one] at h
  exact lt_of_lt_of_le (by positivity) h

end Polygon.Angles
