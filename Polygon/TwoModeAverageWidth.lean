import Polygon.TwoModeAverage

/-! # The sharp width bound for planar Dirichlet trials

Use the logarithmic derivative of the first transverse sine. It only
needs to be smooth near the support of each trial. The resulting
divergence integrates to zero, and the other term is a square. -/

noncomputable section
namespace Polygon.Trials.Slab
open Real MeasureTheory Set Filter
open scoped ContDiff Topology

private def cotangent (κ r : ℝ) := κ * cos (κ*r) / sin (κ*r)

private lemma cotangent_deriv {κ r : ℝ} (hr : sin (κ*r) ≠ 0) :
    HasDerivAt (cotangent κ) (-(κ^2 + cotangent κ r ^ 2)) r := by
  have hd := (hasDerivAt_id' r).const_mul κ
  apply ((hd.cos.const_mul κ).div hd.sin hr).congr_deriv
  simp only [cotangent]
  field_simp
  ring

variable {x v p : Plane} {u : Plane → ℝ} {w : ℝ}

private lemma sine_ne (hw : 0 < w) {r : ℝ} (hr : r ∈ Ioo 0 w) : sin (π/w * r) ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hr.1)
    ((mul_lt_mul_of_pos_left hr.2 (by positivity : 0 < π/w)).trans_eq
      (div_mul_cancel₀ π hw.ne'))).ne'

private def current (x v : Plane) (w : ℝ) (u : Plane → ℝ) :=
  (cotangent (π/w) ∘ height x v) * (u * u)

private lemma supported : tsupport (current x v w u) ⊆ tsupport u := by
  unfold current
  exact tsupport_mul_subset_right.trans tsupport_mul_subset_right

private lemma regular (hw : 0 < w) (hu : Smooth u)
    (h : ∀ p ∈ tsupport u, height x v p ∈ Ioo 0 w) : Smooth (current x v w u) := by
  have hc : ContDiff ℝ ∞ (height x v) :=
    (innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun p => ?_), ?_⟩
  · by_cases hp : p ∈ tsupport u
    · have he : ContDiffAt ℝ ∞ (cotangent (π/w)) (height x v p) := by
        unfold cotangent
        have hne := sine_ne hw (h p hp)
        fun_prop (disch := assumption)
      exact (he.comp p hc.contDiffAt).mul (hu.cd.mul hu.cd).contDiffAt
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun he => hp (supported he)))
  · exact (show HasCompactSupport (u * u) from hu.cp.mul_left).mul_left

private lemma current_le (hv : ‖v‖ = 1) (hw : 0 < w) (hu : Smooth u)
    (h : ∀ p ∈ tsupport u, height x v p ∈ Ioo 0 w) (p : Plane) :
    fderiv ℝ (current x v w u) p v ≤ ‖fderiv ℝ u p‖^2 - (π/w)^2 * (u p)^2 := by
  by_cases hp : p ∈ tsupport u
  · have hA := (cotangent_deriv (sine_ne hw (h p hp))).comp_hasFDerivAt p (height_deriv x v p)
    have hd := hu.cd.differentiable (by simp) p
    have hb : |fderiv ℝ u p v| ≤ ‖fderiv ℝ u p‖ := by
      simpa only [Real.norm_eq_abs,hv,mul_one] using (fderiv ℝ u p).le_opNorm v
    have hc := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hc
    rw [current,fderiv_mul hA.differentiableAt (hd.mul hd),hA.fderiv,fderiv_mul hd hd]
    simp only [add_apply,smul_apply,
      Function.comp_apply,Pi.mul_apply,smul_eq_mul,innerSL_apply_apply,
      real_inner_self_eq_norm_sq,hv,one_pow]
    nlinarith only [hc,sq_nonneg (fderiv ℝ u p v - cotangent (π/w) (height x v p) * u p)]
  have hz : p ∉ tsupport (current x v w u) := fun he => hp (supported he)
  rw [(away hz).2,(away hp).1]
  simp

private lemma divergence {F : Plane → ℝ} (hf : Smooth F) (v : Plane) :
    Integrable (fun p => fderiv ℝ F p v) ∧ (∫ p, fderiv ℝ F p v) = 0 := by
  have hi : Integrable (fun p => fderiv ℝ F p v) :=
    ((hf.cd.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hf.cp.fderiv ℝ).comp_left (g:=fun L : Plane →L[ℝ] ℝ => L v) (by simp))
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (v:=v) (f:=fun _ : Plane => (1:ℝ)) (g:=F)
    (by simp) (by simpa using hi)
    (by simpa using hf.cd.continuous.integrable_of_hasCompactSupport hf.cp)
    (fun _ _ => differentiableAt_const _) (fun p _ => hf.cd.differentiable (by simp) p)
  exact ⟨hi,by simpa using he⟩

theorem bound (hv : ‖v‖ = 1) (hw : 0 < w) (hu : Smooth u)
    (h : ∀ p ∈ tsupport u, height x v p ∈ Ioo 0 w) :
    π^2/w^2 * mass u ≤ energy u := by
  obtain ⟨hi,he⟩ := divergence (regular hw hu h) v
  have hc := hu.mass_int.const_mul ((π/w)^2)
  have hb := integral_mono hi (hu.energy_int.sub hc) (current_le hv hw hu h)
  simp only [Pi.sub_apply] at hb
  rw [he,integral_sub hu.energy_int hc,integral_const_mul,div_pow] at hb
  exact sub_nonneg.mp hb

variable {K : Body}

private lemma height_interior (hv : ‖v‖ = 1)
    (h : ∀ p ∈ K.pts, height x v p ∈ Icc 0 w) (hp : p ∈ interior K.pts) :
    height x v p ∈ Ioo 0 w := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have he (t : ℝ) (ht : |t| < r) : height x v p + t ∈ Icc 0 w := by
    have hin : p + t • v ∈ K.pts := by
      apply hball
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs]
      exact ht
    have hs := h _ hin
    rw [height,add_sub_right_comm,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at hs
    exact hs
  have hh := half_pos hr
  have h₁ := he (-(r/2)) (by rw [abs_neg,abs_of_pos hh]; exact half_lt_self hr)
  have h₂ := he (r/2) (by rw [abs_of_pos hh]; exact half_lt_self hr)
  exact ⟨by linarith [h₁.1],by linarith [h₂.2]⟩

theorem admissible_bound (hv : ‖v‖ = 1) (hw : 0 < w)
    (h : ∀ p ∈ K.pts, height x v p ∈ Icc 0 w) {j : ℕ} {b : ℝ}
    (hb : admissible K j b) : π^2/w^2 ≤ b := by
  obtain ⟨V,hfin,hd,hV⟩ := hb
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hd]; omega)
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  have hu' : (u : Plane → ℝ) ≠ 0 := fun h0 => hu (Subtype.ext h0)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu'
  obtain ⟨hcd,hcp,hs,he⟩ := hV u u.property
  have hu₁ : Smooth u.val := ⟨hcd,hcp⟩
  have hm : 0 < mass u.val := integral_pos_of_integrable_nonneg_nonzero
    (hcd.continuous.pow 2) hu₁.mass_int (fun _ => sq_nonneg _) (x:=y) (pow_ne_zero _ hy)
  exact (mul_le_mul_iff_left₀ hm).mp
    ((bound hv hw hu₁ (fun _ hp => height_interior hv h (hs hp))).trans he)

/-- The transverse first Dirichlet eigenvalue of the containing strip
bounds every variational eigenvalue of the body from below. -/
theorem sharp_width (hv : ‖v‖ = 1) (hw : 0 < w)
    (h : ∀ p ∈ K.pts, height x v p ∈ Icc 0 w) (j : ℕ) :
    π^2/w^2 ≤ eigen K j := by
  apply le_csInf (show {b | admissible K j b}.Nonempty from exists_admissible K j)
  exact fun _ hb => admissible_bound hv hw h hb

/-- Positive widths of all closed strips enclosing K. -/
def widths (K : Body) : Set ℝ :=
  {w | 0 < w ∧ ∃ x v : Plane, ‖v‖ = 1 ∧ ∀ p ∈ K.pts, height x v p ∈ Icc 0 w}

def minimumWidth (K : Body) := sInf (widths K)

lemma widths_nonempty (K : Body) : (widths K).Nonempty := by
  let v : Plane := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨M,hM⟩ := K.compact.exists_bound_of_continuousOn
    (f:=fun p => inner ℝ v p) (by fun_prop)
  let r := |M| + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨2*r,by positivity,-(r • v),v,hv,fun p hp => ?_⟩
  have hb : |inner ℝ v p| ≤ r := by
    rw [← Real.norm_eq_abs]
    exact (hM p hp).trans ((le_abs_self _).trans (lt_add_one _).le)
  rw [height,sub_neg_eq_add,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hv,one_pow,mul_one]
  constructor <;> linarith [abs_le.mp hb]

theorem positive_eigen (K : Body) (j : ℕ) : 0 < eigen K j := by
  obtain ⟨w,hw,x,v,hv,h⟩ := widths_nonempty K
  exact lt_of_lt_of_le (by positivity) (sharp_width hv hw h j)

/-- A common upper bound on a Dirichlet eigenvalue prevents collapse
of the transverse width in every direction. -/
theorem width_lower {M : ℝ} {j : ℕ} (hb : eigen K j ≤ M) :
    π / √M ≤ minimumWidth K := by
  have hp := (positive_eigen K j).trans_le hb
  apply le_csInf (widths_nonempty K)
  rintro w ⟨hw,x,v,hv,h⟩
  have ha := (div_le_iff₀ (sq_pos_of_pos hw)).mp ((sharp_width hv hw h j).trans hb)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  have hh : π^2 ≤ (w * √M)^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le,mul_comm]
    exact ha
  exact le_of_sq_le_sq hh (by positivity)

theorem minimumWidth_pos (K : Body) : 0 < minimumWidth K :=
  lt_of_lt_of_le (div_pos pi_pos (Real.sqrt_pos.mpr (positive_eigen K 0)))
    (width_lower (le_refl (eigen K 0)))

theorem sharp_minimum_width (K : Body) (j : ℕ) :
    π^2 / (minimumWidth K)^2 ≤ eigen K j := by
  have hp := positive_eigen K j
  have hw := minimumWidth_pos K
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp (width_lower (le_refl (eigen K j)))
  have hh := pow_le_pow_left₀ pi_pos.le h 2
  rw [mul_pow,Real.sq_sqrt hp.le,mul_comm] at hh
  exact (div_le_iff₀ (sq_pos_of_pos hw)).mpr hh

end Polygon.Trials.Slab
