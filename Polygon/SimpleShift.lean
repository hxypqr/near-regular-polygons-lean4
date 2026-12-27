import Polygon.SimpleBase

/-! A compact tube of interior segments and a translation bound along that tube. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Topology

variable {K : Body} {z : Scalar} {h : Plane} {A S : Set Plane}

lemma crossing_measurable (K : Body) (z : Scalar) (h : Plane) :
    MeasurableSet (crossing K z h) := by
  have ht : Measurable (fun x : Plane => x+h) := (continuous_id.add continuous_const).measurable
  have hz : Measurable (fun x => z x) := (Lp.stronglyMeasurable z).measurable
  exact isOpen_interior.measurableSet.inter ((isOpen_interior.measurableSet.preimage ht).inter
    ((measurableSet_lt measurable_const hz).inter
      (measurableSet_lt (hz.comp ht) measurable_const)))

lemma crossing_tube (hp : 0 < volume (crossing K z h)) :
    ∃ A S : Set Plane, IsCompact A ∧ 0 < volume A ∧ A ⊆ crossing K z h ∧
      IsCompact S ∧ S ⊆ interior K.pts ∧
      ∀ x ∈ A, ∀ t ∈ Icc (0:ℝ) 1, x+t • h ∈ S := by
  obtain ⟨A,hsub,hA,hpos⟩ := (crossing_measurable K z h).exists_lt_isCompact hp
  let F := fun p : Plane × ℝ => p.1 + p.2 • h
  have hc : Continuous F := by unfold F; fun_prop
  refine ⟨A, F '' (A ×ˢ Icc (0:ℝ) 1), hA, hpos, hsub,
    (hA.prod isCompact_Icc).image hc, ?_, ?_⟩
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    have hs := hsub hx
    have hf : F (x,t) = (1-t) • x + t • (x+h) := by
      change x + t • h = _
      module
    rw [hf]
    exact K.convex.interior hs.1 hs.2.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · exact fun x hx t ht => ⟨(x,t), ⟨hx,ht⟩, rfl⟩

lemma tube_setIntegral (hS : IsCompact S) (hA : IsCompact A) {v : Plane}
    (hsub : ∀ x ∈ A, x+v ∈ S) {f : Plane → ℝ} (hc : Continuous f)
    (hf : ∀ x, 0 ≤ f x) :
    (∫ x in A, f (x+v)) ≤ (∫ x in S, f x) := by
  have hi : Integrable (S.indicator f) :=
    (integrable_indicator_iff hS.measurableSet).mpr (hc.continuousOn.integrableOn_compact hS)
  calc
    _ = ∫ x in A, S.indicator f (x+v) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
      exact (Set.indicator_of_mem (hsub x hx) f).symm
    _ ≤ ∫ x, S.indicator f (x+v) := by
      apply setIntegral_le_integral (hi.comp_add_right v)
      exact Eventually.of_forall fun x => Set.indicator_nonneg (fun y _ => hf y) _
    _ = _ := by rw [integral_add_right_eq_self, integral_indicator hS.measurableSet]

lemma tube_pointwise {g : Plane → ℝ} (hg : Trials.Smooth g) (x h : Plane) :
    |g (x+h) - g x| ≤ ∫ t in Icc (0:ℝ) 1, ‖h‖ * (1 + ‖fderiv ℝ g (x+t • h)‖^2) := by
  have hdf := hg.cd.continuous_fderiv (by simp)
  have hd : Continuous (fun t : ℝ => fderiv ℝ g (x+t • h) h) :=
    (hdf.comp (show Continuous (fun t : ℝ => x+t • h) by fun_prop)).clm_apply continuous_const
  have hdx : Continuous (fun t : ℝ => ‖h‖ * (1 + ‖fderiv ℝ g (x+t • h)‖^2)) :=
    continuous_const.mul (continuous_const.add ((hdf.comp
      (show Continuous (fun t : ℝ => x+t • h) by fun_prop)).norm.pow 2))
  rw [← segment_formula hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hd.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (hdx.continuousOn.integrableOn_compact isCompact_Icc)
  intro t
  refine ((fderiv ℝ g (x+t • h)).le_opNorm h).trans ?_
  change _ ≤ ‖h‖ * (1 + ‖fderiv ℝ g (x+t • h)‖^2)
  rw [mul_comm ‖h‖]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (‖fderiv ℝ g (x+t • h)‖ - 1/2)])
    (norm_nonneg _)

set_option maxHeartbeats 600000 in
lemma tube_estimate (hS : IsCompact S) (hA : IsCompact A)
    (htube : ∀ x ∈ A, ∀ t ∈ Icc (0:ℝ) 1, x+t • h ∈ S)
    {g : Plane → ℝ} (hg : Trials.Smooth g) :
    (∫ x in A, |g (x+h) - g x|) ≤
      ‖h‖ * (volume.real S + ∫ x in S, ‖fderiv ℝ g x‖^2) := by
  let f := fun x => 1 + ‖fderiv ℝ g x‖^2
  have hdf := hg.cd.continuous_fderiv (by simp)
  have hc : Continuous f := continuous_const.add (hdf.norm.pow 2)
  have hf : ∀ x, 0 ≤ f x := fun x => add_nonneg zero_le_one (sq_nonneg _)
  let D := fun x (t : ℝ) => ‖h‖ * f (x + t • h)
  have hD : Continuous (Function.uncurry D) := continuous_const.mul
    (hc.comp (show Continuous (fun p : Plane × ℝ => p.1 + p.2 • h) by fun_prop))
  have hi := compact_swap (μ:=volume) (ν:=volume) hA
    (isCompact_Icc (a:=0) (b:=1)) hD
  have hx (x : Plane) : |g (x+h) - g x| ≤ ∫ t in Icc (0:ℝ) 1, D x t :=
    tube_pointwise hg x h
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (∫ x in A, D x t) ≤ ‖h‖ * (∫ x in S, f x) := by
    unfold D
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (tube_setIntegral hS hA (fun x hx => htube x hx t ht) hc hf) (norm_nonneg _)
  have hu : Continuous (fun x => |g (x+h) - g x|) :=
    ((hg.cd.continuous.comp (continuous_id.add continuous_const)).sub hg.cd.continuous).abs
  calc
    _ ≤ ∫ x in A, ∫ t in Icc (0:ℝ) 1, D x t :=
      integral_mono (hu.continuousOn.integrableOn_compact hA) hi.integral_prod_left hx
    _ = ∫ t in Icc (0:ℝ) 1, ∫ x in A, D x t := integral_integral_swap hi
    _ ≤ ∫ _ in Icc (0:ℝ) 1, ‖h‖ * (∫ x in S, f x) := by
      apply integral_mono_ae hi.integral_prod_right
        (integrableOn_const isCompact_Icc.measure_ne_top)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
      exact ht t ht'
    _ = _ := by
      unfold f
      have h1 : IntegrableOn (fun _ : Plane => (1:ℝ)) S volume :=
        integrableOn_const hS.measure_ne_top
      have h2 : IntegrableOn (fun x => ‖fderiv ℝ g x‖^2) S volume :=
        (hdf.norm.pow 2).continuousOn.integrableOn_compact hS
      rw [integral_add h1 h2]
      simp [Real.volume_real_Icc]

theorem crossing_estimate (K : Body) : CrossingEstimate K := by
  intro z h hp
  obtain ⟨A,S,hA,ha,hsub,hS,hSK,htube⟩ := crossing_tube hp
  exact ⟨A,S,hA,ha,hsub,hS,hSK, fun _ hg => tube_estimate hS hA htube hg⟩

end Polygon.Strict
