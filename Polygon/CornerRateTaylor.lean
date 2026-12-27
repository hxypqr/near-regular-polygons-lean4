import Polygon.CornerRateVariation

/-! A one-sided second-order comparison by two applications of
Rolle's argument. The first derivative is continuous. Its right
derivative is allowed to jump at changes of the active set. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {b : ℝ}

private lemma right_minimum {f : ℝ → ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b)) (he : f 0 = f b) :
    ∃ u ∈ Ico (0:ℝ) b, ∀ d, HasDerivWithinAt f d (Ici u) u → 0 ≤ d := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hc
  have hm' : ∃ u ∈ Ico (0:ℝ) b, ∀ y ∈ Icc (0:ℝ) b, f u ≤ f y := by
    rcases hx.2.eq_or_lt with h|h
    · refine ⟨0,⟨le_rfl,hb⟩,fun y hy => ?_⟩
      rw [he,← h]
      exact hm hy
    exact ⟨x,⟨hx.1,h⟩,fun _ hy => hm hy⟩
  obtain ⟨u,hu,hmin⟩ := hm'
  refine ⟨u,hu,?_⟩
  intro d hd
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show u ∉ Ioi u by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hu.2).filter_mono nhdsWithin_le_nhds]
    with y (hy : u < y) (hy' : y < b)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin y ⟨hu.1.trans hy.le,hy'.le⟩)) (sub_nonneg.mpr hy.le)

/-- The mean quadratic coefficient is bracketed by two right second
derivatives. This avoids a global twice-differentiability condition. -/
theorem second_order_points {f v : ℝ → ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b)) (hv : ContinuousOn v (Icc 0 b))
    (hd : ∀ x ∈ Ioo (0:ℝ) b, HasDerivAt f (v x) x) :
    ∃ u ∈ Ico (0:ℝ) b, ∃ w ∈ Ico (0:ℝ) b, ∀ p q,
      HasDerivWithinAt v (2*p) (Ici u) u →
      HasDerivWithinAt v (2*q) (Ici w) w →
      b^2*p ≤ f b - f 0 - b*v 0 ∧ f b - f 0 - b*v 0 ≤ b^2*q := by
  let a := (f b-f 0-b*v 0)/b^2
  let g := fun x : ℝ => f x - x*v 0 - a*x^2
  let d := fun x : ℝ => v x - v 0 - a*(2*x)
  have hgc : ContinuousOn g (Icc 0 b) := by unfold g; fun_prop
  have hdc : ContinuousOn d (Icc 0 b) := by unfold d; fun_prop
  have hge : g 0 = g b := by
    unfold g a
    field_simp
    ring
  have hgd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) b) : HasDerivAt g (d x) x := by
    have hg := ((hd x hx).sub ((hasDerivAt_id' x).mul_const (v 0))).sub
      (((hasDerivAt_id' x).pow 2).const_mul a)
    simpa [g,d,Pi.sub_def] using! hg
  obtain ⟨t,ht,hde⟩ := exists_hasDerivAt_eq_zero hb hgc hge hgd
  have hde' : d 0 = d t := by rw [hde]; simp [d]
  have hdc' := hdc.mono (Icc_subset_Icc_right ht.2.le)
  obtain ⟨w,hw,hq⟩ := right_minimum ht.1 hdc' hde'
  obtain ⟨u,hu,hp⟩ := right_minimum ht.1 hdc'.neg (congrArg Neg.neg hde')
  refine ⟨u,⟨hu.1,hu.2.trans ht.2⟩,w,⟨hw.1,hw.2.trans ht.2⟩,?_⟩
  intro p q hpu hqw
  have hg (x y : ℝ) (hy : HasDerivWithinAt v (2*y) (Ici x) x) :
      HasDerivWithinAt d (2*y - 2*a) (Ici x) x := by
    have hl := (hy.sub_const (v 0)).sub
      ((((hasDerivAt_id' x).const_mul 2).const_mul a).hasDerivWithinAt (s:=Ici x))
    simpa [d,Pi.sub_def,mul_comm a (2:ℝ)] using! hl
  have h₁ : p ≤ a := by linarith only [hp _ (hg u p hpu).neg]
  have h₂ : a ≤ q := by linarith only [hq _ (hg w q hqw)]
  exact ⟨(le_div_iff₀' (by positivity : 0 < b^2)).mp h₁,
    (div_le_iff₀' (by positivity : 0 < b^2)).mp h₂⟩

end Polygon.CornerRate
