import Polygon.CapacityHelmLift

/-! In three dimensions the derivative of the normalized averaging
kernel is a scalar multiple of the full Laplacian of the bump. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set

def dh (r : ℝ) (p : Space) := (horiz r p + vertical r p)/(2*r^2)
def mean (F : Space → ℝ) (r : ℝ) := ∫ p, F p * h r p

variable {r : ℝ} {F : Space → ℝ}

lemma h_deriv (hr : 0 < r) (p : Space) : HasDerivAt (fun s => h s p) (dh r p) r := by
  have ha : HasDerivAt (fun s => a s p) (2*d p/r^3) r := by
    have hz : r^2 ≠ 0 := by positivity
    have ht := (((hasDerivAt_const r (d p)).div ((hasDerivAt_id' r).pow 2) hz).const_sub 1)
    convert! ht using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hh := ((g_deriv _).comp r ha).div ((hasDerivAt_id' r).pow 3) (show r^3 ≠ 0 by positivity)
  convert! hh using 1
  simp only [Pi.pow_apply,dh,horiz,vertical,Function.comp_apply]
  unfold d
  field_simp
  ring

lemma mul_integrable (hf : Continuous F) {G : Space → ℝ} (hg : Continuous G)
    (hs : HasCompactSupport G) : Integrable (fun p => F p * G p) :=
  (hf.mul hg).integrable_of_hasCompactSupport hs.mul_left

lemma h_bound (hr : 0 < r) (hf : Continuous F) :
    ∃ b : Space → ℝ, Integrable b ∧ ∀ p, ∀ t ∈ Icc (r/2) (2*r), ‖F p * dh t p‖ ≤ b p := by
  classical
  let S := Icc (r/2) (2*r) ×ˢ closedBall (0:Space) (2*r)
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun q : ℝ × Space => F q.2 * dh q.1 q.2) S := by
    intro q hq
    have hn : q.1 ≠ 0 := ne_of_gt ((half_pos hr).trans_le hq.1.1)
    apply ContinuousAt.continuousWithinAt
    have hg₁ := hg.continuous
    have hg₂ := hg'
    unfold dh horiz vertical a d
    fun_prop (disch:=simp [hn])
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨(closedBall (0:Space) (2*r)).indicator fun _ => C,
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne),?_⟩
  intro p t ht
  by_cases hp : p ∈ closedBall (0:Space) (2*r)
  · rw [indicator_of_mem hp]
    exact hC (t,p) ⟨ht,hp⟩
  rw [indicator_of_notMem hp]
  simp only [mem_closedBall, dist_zero_right,not_le] at hp
  have hz := outside ((half_pos hr).trans_le ht.1) (ht.2.trans hp.le)
  simp [dh,horiz,vertical,hz.2.1,hz.2.2]

lemma mean_deriv (hr : 0 < r) (hf : Continuous F) :
    HasDerivAt (mean F) (((∫ p, F p * horiz r p) + (∫ p, F p * vertical r p))/(2*r^2)) r := by
  obtain ⟨b,hb,hd⟩ := h_bound hr hf
  have he : ((∫ p, F p * horiz r p) + (∫ p, F p * vertical r p))/(2*r^2) =
      ∫ p, F p * dh r p := by
    simp_rw [dh,← mul_div_assoc,mul_add]
    rw [integral_div,integral_add (mul_integrable hf (cont_horizontal r) (cp_horiz hr))
      (mul_integrable hf (cont_vertical r) (cp_vertical hr))]
  rw [he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t p => F p * h t p)
    (F' := fun t p => F p * dh t p)
    (Icc_mem_nhds (half_lt_self hr) (by linarith : r < 2*r))
    (Eventually.of_forall fun t => (hf.mul (smooth_h t).continuous).aestronglyMeasurable)
    (mul_integrable hf (smooth_h r).continuous (cp_h hr))
    (hf.mul (((cont_horizontal r).add (cont_vertical r)).div_const _)).aestronglyMeasurable
    (Eventually.of_forall hd) hb ?_).2
  exact Eventually.of_forall fun p t ht => (h_deriv ((half_pos hr).trans_le ht.1) p).const_mul _

end Polygon.Strict.Helm.Lift
