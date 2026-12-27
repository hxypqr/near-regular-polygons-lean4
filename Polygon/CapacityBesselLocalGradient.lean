import Polygon.CapacityBesselWeakGradient

/-! A smooth local representative has classical derivative almost
everywhere equal to the vector component of its Dirichlet pair. -/

noncomputable section
namespace Polygon.Strict
open Set MeasureTheory Filter
open scoped Topology ContDiff

private theorem local_test {U : Set Plane} {f g : Plane → ℝ}
    (hf : ∀ p ∈ U, ContinuousAt f p) (hg : Trials.Smooth g) (hs : tsupport g ⊆ U) :
    Integrable (fun p => f p * g p) := by
  have hc : Continuous (f * g) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ tsupport g
    · exact (hf p (hs hp)).mul hg.cd.continuous.continuousAt
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      simp [hq]
  exact hc.integrable_of_hasCompactSupport hg.cp.mul_left

theorem local_gradient {K : Body} {z : Pair} (hz : z ∈ H0 K)
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p) (he : ∀ᵐ p ∂volume, p ∈ U → z.1 p = f p) :
    ∀ᵐ p ∂volume, p ∈ U → z.2 p = grad f p := by
  have hcomp (i : Fin 2) : ∀ᵐ p ∂volume, p ∈ U → z.2 p i - D i f p = 0 := by
    have hder : ∀ p ∈ U, ContinuousAt (D i f) p := fun p hp =>
      (((hf p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    have hcont : ContinuousOn (D i f) U := fun p hp => (hder p hp).continuousWithinAt
    have hw : MemLp (fun p => z.2 p i) 2 volume :=
      (Lp.memLp z.2).continuousLinearMap_comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) i)
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hw.locallyIntegrable (by simp)).locallyIntegrableOn U).sub
        (hcont.locallyIntegrableOn hU.measurableSet)) ?_
    intro g hcd hcp hs
    have hg : Trials.Smooth g := ⟨hcd,hcp⟩
    have hs' : tsupport (D i g) ⊆ U :=
      (tsupport_comp_subset (g := fun L : Plane →L[ℝ] ℝ => L (axis i)) (by simp)
        (fderiv ℝ g)).trans ((tsupport_fderiv_subset ℝ).trans hs)
    have hc := fun p hp => (hf p hp).continuousAt
    have ha := local_test hder hg hs
    have hb := local_test hc (D_smooth hg i) hs'
    have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ha hb
      (local_test hc hg hs) (fun p hp => (hf p (hs hp)).differentiableAt (by simp))
      (fun p _ => hg.cd.differentiable (by simp) p)
    have hj : (∫ p, z.1 p * D i g p) = ∫ p, f p * D i g p := by
      apply integral_congr_ae
      filter_upwards [he] with p hp
      by_cases h : p ∈ tsupport (D i g)
      · rw [hp (hs' h)]
      · have h₀ : D i g p = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
        simp [h₀]
    have ha' : Integrable (fun p => g p * D i f p) := by
      simpa only [mul_comm] using ha
    have hz' : Integrable (fun p => g p * z.2 p i) := (scalar_mem hg).integrable_mul hw
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub hz' ha',weak_partial hz hg i,hj]
    have hi' : (∫ p, f p * D i g p) = - ∫ p, D i f p * g p := hi
    rw [hi',neg_neg,sub_eq_zero]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  filter_upwards [ae_all_iff.mpr hcomp] with p hp h
  ext i
  rw [grad_component]
  exact sub_eq_zero.mp (hp i h)

end Polygon.Strict
