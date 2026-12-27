import Polygon.CapacityTrials
import Polygon.CapacityMultiplier

/-! # Second order expansion along Brownian increments

Removing the first derivative leaves a difference quotient equal to
the quadratic form of the Hessian at an intermediate point. Scaling
the increment by √(2h) absorbs the factor one half in Taylor's formula. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel.Free
open Set Filter Topology Real Capacity.Dirichlet
open scoped ContDiff

private lemma taylor {f g k : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s, HasDerivAt g (k s) s) {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Ioo 0 r, f r - f 0 - r*g 0 = r^2/2*k s := by
  let a := (f r-f 0-r*g 0)/r^2
  let F := fun x : ℝ => f x - x*g 0 - a*x^2
  let G := fun x : ℝ => g x - g 0 - a*(2*x)
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have h := ((hf x).sub ((hasDerivAt_id' x).mul_const (g 0))).sub
      (((hasDerivAt_id' x).pow 2).const_mul a)
    simpa [F,G,Pi.sub_def] using! h
  have hG (x : ℝ) : HasDerivAt G (k x-a*2) x := by
    have h := ((hg x).sub_const (g 0)).sub (((hasDerivAt_id' x).const_mul 2).const_mul a)
    simpa [G,Pi.sub_def] using! h
  have he : F 0 = F r := by
    unfold F a
    field_simp
    ring
  obtain ⟨t,ht,h₁⟩ := exists_hasDerivAt_eq_zero hr
    (fun x _ => (hF x).continuousAt.continuousWithinAt) he (fun x _ => hF x)
  have he' : G 0 = G t := by rw [h₁]; simp [G]
  obtain ⟨s,hs,h₂⟩ := exists_hasDerivAt_eq_zero ht.1
    (fun x _ => (hG x).continuousAt.continuousWithinAt) he' (fun x _ => hG x)
  refine ⟨s,⟨hs.1,hs.2.trans ht.2⟩,?_⟩
  rw [sub_eq_zero.mp h₂]
  unfold a
  field_simp

variable {f : Plane → ℝ}

def hessian (f : Plane → ℝ) := fderiv ℝ (fderiv ℝ f)

def quotient (f : Plane → ℝ) (x : Plane) (h : ℝ) (v : Plane) :=
  (f (x + √(2*h) • v) - f x - √(2*h)*fderiv ℝ f x v)/h

lemma diff (hf : Trials.Smooth f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.cd.fderiv_right (by simp)

lemma apply_diff (hf : Trials.Smooth f) (x v : Plane) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x = (hessian f x).flip v := by
  rw [fderiv_clm_apply ((diff hf).differentiable (by simp) x)
    (differentiableAt_const v)]
  simp [hessian]

lemma lap (hf : Trials.Smooth f) (x : Plane) :
    Strict.lap f x = hessian f x (Strict.axis 0) (Strict.axis 0) +
      hessian f x (Strict.axis 1) (Strict.axis 1) := by
  have he (i : Fin 2) : fderiv ℝ (Strict.D i f) x = (hessian f x).flip (Strict.axis i) :=
    apply_diff hf x (Strict.axis i)
  simp only [Strict.lap,Strict.D,Pi.add_apply,he,ContinuousLinearMap.flip_apply]

lemma intermediate (hf : Trials.Smooth f) (x v : Plane) {h : ℝ} (hh : 0 < h) :
    ∃ s ∈ Ioo 0 (√(2*h)), quotient f x h v = hessian f (x+s • v) v v := by
  let F := fun s : ℝ => x + s • v
  have hd (s : ℝ) : HasDerivAt F v s := by
    simpa [F] using ((hasDerivAt_id' s).smul_const v).const_add x
  have hd₁ (s : ℝ) : HasDerivAt (fun r => f (F r)) (fderiv ℝ f (F s) v) s :=
    (hf.cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd s)
  have hd₂ (s : ℝ) : HasDerivAt (fun r => fderiv ℝ f (F r) v)
      (hessian f (F s) v v) s := by
    have hv : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (F s) :=
      ((diff hf).differentiable (by simp) _).clm_apply (differentiableAt_const _)
    have he := hv.hasFDerivAt.comp_hasDerivAt s (hd s)
    rw [apply_diff hf] at he
    exact he
  obtain ⟨s,hs,he⟩ := taylor hd₁ hd₂ (show 0 < √(2*h) by positivity)
  simp only [F,zero_smul,add_zero,sq_sqrt (show 0 ≤ 2*h by positivity)] at he
  refine ⟨s,hs,?_⟩
  unfold quotient
  rw [he]
  field_simp

lemma limit (hf : Trials.Smooth f) (x v : Plane) :
    Tendsto (fun h => quotient f x h v) (𝓝[>] (0:ℝ)) (𝓝 (hessian f x v v)) := by
  have hc : Continuous (fun s : ℝ => hessian f (x+s • v) v v) :=
    ((((diff hf).continuous_fderiv (by simp)).comp
      (show Continuous (fun s : ℝ => x+s • v) by fun_prop)).clm_apply
      continuous_const).clm_apply continuous_const
  have hl : Tendsto (fun h : ℝ => √(2*h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using
      ((show Continuous (fun h : ℝ => √(2*h)) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε hε
  filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds hδ)] with r hr hr'
  obtain ⟨s,hs,he⟩ := intermediate hf x v hr
  rw [he]
  simpa only [zero_smul,add_zero] using h (show dist s 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]
    exact hs.2.trans hr')

lemma bound (hf : Trials.Smooth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : Plane, ∀ h : ℝ, 0 < h →
      ‖quotient f x h v‖ ≤ C * ‖v‖^2 := by
  obtain ⟨C,hC,hb⟩ := bounded_compact ((diff hf).continuous_fderiv (by simp))
    ((hf.cp.fderiv ℝ).fderiv ℝ)
  refine ⟨C,hC,fun x v h hh => ?_⟩
  obtain ⟨s,_,he⟩ := intermediate hf x v hh
  rw [he,sq,← mul_assoc]
  exact ((hessian f _ v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (((hessian f _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
    (norm_nonneg _))

end CornerRate.Kernel.Free
end Polygon
