import Polygon.OrbitSectorCaloric

/-! # A fixed loss at each wall for any scaled Gaussian step -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Tangential Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

private def clip (θ : ℝ) (v : Plane) := min 1 (max 0 (1-face θ v))

private lemma clip_nonneg (θ : ℝ) (v : Plane) : 0 ≤ clip θ v :=
  le_min zero_le_one (le_max_left ..)

private lemma clip_cont (θ : ℝ) : Continuous (clip θ) :=
  continuous_const.min (continuous_const.max
    (continuous_const.sub (face θ).continuous_of_finiteDimensional))

private lemma clip_le (θ : ℝ) (v : Plane) : ‖clip θ v‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (clip_nonneg θ v)]
  exact min_le_left .. 

private lemma clip_lt (θ : ℝ) : (∫ p, clip θ (Free.V p) ∂standard) < 1 := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have he := Free.scale (clip θ) (clip_cont θ).measurable 0 ht
  simp only [show 2*((1:ℝ)/2) = 1 by norm_num,sqrt_one,one_smul,zero_add] at he
  change (∫ y, gauss (1/2) 0 y * clip θ y) = _ at he
  rw [← he]
  conv_rhs => rw [← gauss_mass ht (0:Plane)]
  rw [← sub_pos]
  rw [← integral_sub (gauss_int ht _) (free_int ht (clip_cont θ).measurable (clip_le θ) _)]
  apply integral_pos_of_integrable_nonneg_nonzero (x:=Tangential.ray 1 θ)
  · have hc : Continuous (gauss (1/2) (0:Plane)) := by unfold gauss; fun_prop
    exact hc.sub (hc.mul (clip_cont θ))
  · exact (gauss_int ht _).sub (free_int ht (clip_cont θ).measurable (clip_le θ) _)
  · intro y
    exact sub_nonneg.mpr (mul_le_of_le_one_right (gauss_pos ht 0 y) (min_le_left ..))
  simp only [clip,Tangential.eval,sub_self,cos_zero,one_mul,max_self,min_eq_right zero_le_one,
    mul_zero,sub_zero,gauss]
  positivity

variable {δ : ℝ} {x : Plane}

set_option maxHeartbeats 600000 in
theorem wall_loss (hd : δ ∈ Ioo 0 π) (hx : x ∉ cone δ) :
    ∃ c : ℝ, c < 1 ∧ ∀ h > 0, ∀ᶠ y in 𝓝 x, (∫ z, kernel δ h y z) ≤ c := by
  obtain ⟨θ,hθ,hx'⟩ : ∃ θ, (∀ z ∈ cone δ, face θ z < 0) ∧ 0 ≤ face θ x := by
    by_cases h : face 0 x < 0
    · exact ⟨δ,fun z hz => hz.2,le_of_not_gt (fun h' => hx ⟨h,h'⟩)⟩
    exact ⟨0,fun z hz => hz.1,le_of_not_gt h⟩
  obtain ⟨c,hc,hc'⟩ := exists_between (clip_lt θ)
  refine ⟨c,hc',fun h hh => ?_⟩
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let g := fun z : Plane => clip θ ((sqrt (2*h))⁻¹ • (z-x))
  have hg : Continuous g := (clip_cont θ).comp (by fun_prop)
  have hb (z) : ‖g z‖ ≤ 1 := clip_le θ _
  have hl : Tendsto (fun y => ∫ p, g (y + sqrt (2*h) • Free.V p) ∂standard)
      (𝓝 x) (𝓝 (∫ p, clip θ (Free.V p) ∂standard)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _
      (integrable_const _)
    · filter_upwards with p
      have hl' := (hg.comp (continuous_id.add (continuous_const
        (y:=sqrt (2*h) • Free.V p)))).tendsto x
      simpa only [g, Function.comp_def, Pi.add_apply,id_eq,add_sub_cancel_left,
        inv_smul_smul₀ (by positivity : sqrt (2*h) ≠ 0)] using hl'
    · filter_upwards with y
      exact (hg.measurable.comp (measurable_const.add
        ((show Measurable (fun _ : Construction.Pair => sqrt (2*h)) from measurable_const).smul Free.measurable_V))).aestronglyMeasurable
    filter_upwards with y
    exact Eventually.of_forall (fun _ => hb _)
  filter_upwards [hl.eventually (gt_mem_nhds hc)] with y hy
  apply le_trans _ (le_of_lt hy)
  rw [← Free.scale g hg.measurable y hh]
  apply integral_mono (integrable hd hh y) (free_int hh hg.measurable hb y)
  intro z
  change kernel δ h y z ≤ gauss h y z * g z
  by_cases hz : z ∈ cone δ
  · have he : g z = 1 := by
      unfold g clip
      apply min_eq_left
      apply le_max_of_le_right
      rw [map_smul,map_sub,smul_eq_mul]
      have he' : (sqrt (2*h))⁻¹ * (face θ z-face θ x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ((hθ z hz).le.trans hx'))
      linarith
    rw [he,mul_one]
    exact upper δ hh y z
  rw [off δ h y z hz]
  exact mul_nonneg (gauss_pos hh y z) (clip_nonneg _ _)

end CornerRate.Sector
end Polygon
