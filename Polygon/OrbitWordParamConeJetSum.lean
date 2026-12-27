import Polygon.OrbitWordParamConeJetImage

/-! # The exact optical image sum in a translated time coordinate -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Sector
open scoped Classical

namespace Jet
variable {z : Rays} {J : Finset ℤ}

def imageSum (W : Slab) (J : Finset ℤ) (z : Rays) (r : ℝ) : ℂ :=
  ∑ j ∈ J, imageField W j z r

lemma sum_zero {u : ℝ} (hu : u ∉ Ioo W.lo W.hi) (J : Finset ℤ) :
    imageSum W J z =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [W.window_outside hu] with r hr
  simp only [imageSum,imageField,hr,mul_zero,ite_self,Finset.sum_const_zero]

lemma sum_smooth (hl : Legal z.1) (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (hg : ∀ j, visible z j → distanceAt z j < W.lo) (J : Finset ℤ) (u : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (imageSum W J)) (z,u) :=
  ContDiffAt.sum (fun i _ => image_smooth hl hr hs (hg i) u)

lemma reflected_sum (hl : Legal z.1) (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (hg : ∀ j, visible z j → j ∈ J ∧ distanceAt z j < W.lo) (p h T : ℝ) :
    W.reflected z h p T = ∫ r, imageSum W J z r * phase (p/h*(r-T)) := by
  let F (j : ℤ) (r : ℝ) := imageField W j z r * phase (p/h*(r-T))
  have hi (j) (_ : j ∈ J) : IntegrableOn (F j) (Ioc W.lo W.hi) := by
    have hf : Continuous (imageField W j z) := by
      apply continuous_iff_continuousAt.mpr
      intro r
      exact (image_smooth hl hr hs (fun h => (hg j h).2) r).continuousAt.comp
        (f:=fun t => (z,t)) (by fun_prop)
    exact ((hf.mul (show Continuous (fun r => phase (p/h*(r-T))) by unfold phase;fun_prop)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsub : lit z ⊆ J := fun j hj => (hg j ((mem_lit hl.positive _).mp hj)).1
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc W.lo W.hi)]
  · simp only [imageSum,Finset.sum_mul]
    rw [integral_finsetSum _ hi,W.reflected_eq hl.positive,echoes]
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset hsub ?_)
    · intro j hj
      have hv := (mem_lit hl.positive _).mp hj
      have hh : 0 ≤ distanceAt z j := sqrt_nonneg _
      rw [planar,W.direct_action hh (hg j hv).2,integral,intervalIntegral.integral_of_le W.ordered]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr'
      have hχ : W.windowWeight r = W.χ r := by
        rcases hr'.2.eq_or_lt with he | he
        · rw [he,W.right.eq_of_nhds,(W.window_outside (by simp)).eq_of_nhds]
        exact (W.window_inside ⟨hr'.1,he⟩).eq_of_nhds
      simp only [F,imageField,if_pos hv,hχ,Pi.mul_apply]
    intro j _ hj
    have hv := mt (mem_lit hl.positive j).mpr hj
    simp [F,imageField,hv]
  intro r hr'
  rw [(sum_zero (z:=z) (show r ∉ Ioo W.lo W.hi from
    fun h => hr' (Ioo_subset_Ioc_self h)) J).eq_of_nhds,zero_mul]

end Jet
end Polygon.Transfer.NormalForm.Cone.Slab
