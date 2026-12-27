import Polygon.OrbitSectorSemigroup

/-! # Interior continuity of the infinite sector heat kernel

At an interior point one can replace a short initial part of the
semigroup integral by the free Gaussian. The error is uniformly
quadratic in the time removed, by the Brownian fourth-moment bound.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Metric Kernel
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {δ s t : ℝ} {x : Plane}

lemma trunc_le (hd : δ ∈ Ioo 0 π) (n : ℕ) (ht : 0 < t) (x y : Plane) :
    killed (trunc hd n) t x y ≤ kernel δ t x y := by
  haveI := Construction.standard_raw.gaussian.isProbabilityMeasure
  have hsub := subset_iUnion (fun n => survives (trunc hd n) t x y) n
  rw [union_stays hd] at hsub
  exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (gauss_pos ht _ _)

lemma cone_loss (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ s > 0,
      1 - (∫ z, kernel δ s y z) ≤ C*s^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  have hp : x ∈ patch δ n := ⟨hx,by rw [mem_ball,dist_zero_right]; linarith⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((patch_open δ n).mem_nhds hp)
  obtain ⟨C,hC,h⟩ := mass_loss (half_pos hr)
  refine ⟨C,hC,?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy s hs
  have hsub : ball y (r/2) ⊆ interior (trunc hd n).pts := by
    rw [trunc_interior]
    apply Set.Subset.trans _ hb
    intro z hz
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x]
  refine le_trans (sub_le_sub_left ?_ 1) (h _ y hsub s hs)
  exact integral_mono (Kernel.row_integrable _ hs _) (integrable hd hs _) (trunc_le hd n hs y)

def approx (δ s t : ℝ) (y x : Plane) :=
  ∫ z, gauss s x z * kernel δ (t-s) y z

lemma approx_continuous (hd : δ ∈ Ioo 0 π) (hs : 0 < s) (hst : s < t) (y : Plane) :
    Continuous (approx δ s t y) := by
  have ht := sub_pos.mpr hst
  apply continuous_iff_continuousAt.mpr
  intro x
  let B := 1/(4*π*s)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => B * ‖kernel δ (t-s) y z‖) _ _ ((integrable hd ht y).norm.const_mul B)
  · filter_upwards with z
    exact (show Continuous (fun w => gauss s w z * kernel δ (t-s) y z) by
      unfold gauss; fun_prop).tendsto x
  · filter_upwards with w
    exact ((show Continuous (gauss s w) by unfold gauss; fun_prop).measurable.mul
      (row hd _ y)).aestronglyMeasurable
  · filter_upwards with w
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (gauss_upper hs w z) (norm_nonneg _)

lemma approx_error (hd : δ ∈ Ioo 0 π) (hs : 0 < s) (hst : s < t/2) (x y : Plane) :
    |approx δ s t y x - kernel δ t x y| ≤
      1/(4*π*(t/2)) * (1 - ∫ z, kernel δ s x z) := by
  have ht : 0 < t := by linarith
  have hr : 0 < t-s := by linarith
  have hB (z) : kernel δ (t-s) y z ≤ 1/(4*π*(t/2)) := by
    apply (uniform δ hr _ _).trans
    gcongr; linarith
  have ha : Integrable (fun z => gauss s x z * kernel δ (t-s) y z) volume := by
    apply ((gauss_int hs x).mul_const (1/(4*π*(t/2)))).mono'
      (((show Continuous (gauss s x) by unfold gauss; fun_prop).measurable.mul
        (row hd _ y)).aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (gauss_pos hs _ _) (pos δ hr _ _))]
    exact mul_le_mul_of_nonneg_left (hB z) (gauss_pos hs x z)
  have h := semigroup hd hs hr x y
  rw [add_sub_cancel] at h
  have hi : Integrable (fun z => gauss s x z - kernel δ s x z) volume :=
    (gauss_int hs x).sub (integrable hd hs x)
  have he : 1 - (∫ z, kernel δ s x z) = ∫ z, gauss s x z - kernel δ s x z := by
    rw [integral_sub (gauss_int hs x) (integrable hd hs x),gauss_mass hs x]
  rw [approx,← h,← integral_sub ha (product_int hd hs hr x y),he,← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with z
  rw [← sub_mul,Real.norm_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (upper δ hs x z)) (pos δ hr y z))]
  exact (mul_le_mul_of_nonneg_left (hB z) (sub_nonneg.mpr (upper δ hs x z))).trans_eq
    (mul_comm ..)

theorem continuous_left (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (hx : x ∈ cone δ) (y : Plane) :
    ContinuousAt (fun w => kernel δ t w y) x := by
  obtain ⟨C,hC,h⟩ := cone_loss hd hx
  let B := 1/(4*π*(t/2))
  have hp : 0 ≤ B := by unfold B; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl : Tendsto (fun s : ℝ => B*(C*s^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun s : ℝ => B*(C*s^2)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have he' : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < t/2 ∧ B*(C*s^2) < ε/3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos ht)),
      hl.eventually (gt_mem_nhds (by linarith : 0 < ε/3))] with s hs hst he
    exact ⟨hs,hst,he⟩
  obtain ⟨s,hs,hst,he⟩ := he'.exists
  have hc := approx_continuous hd hs (lt_trans hst (half_lt_self ht)) y
  have hb : ∀ᶠ w in 𝓝 x, |approx δ s t y w - kernel δ t w y| < ε/3 := by
    filter_upwards [h] with w hw
    exact (approx_error hd hs hst w y).trans_lt
      ((mul_le_mul_of_nonneg_left (hw s hs) hp).trans_lt he)
  have hj := Metric.tendsto_nhds.mp (hc.tendsto x) (ε/3) (by positivity)
  filter_upwards [hb,hj] with w hw hj
  rw [Real.dist_eq] at hj ⊢
  exact abs_sub_lt_iff.mpr (by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hw
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hj
    obtain ⟨h₅,h₆⟩ := abs_lt.mp hb.self_of_nhds
    constructor <;> linarith)

end CornerRate.Sector
end Polygon
