import Polygon.OrbitSectorOpen

/-! # Reproduction and Gaussian bounds for the infinite sector -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Metric Tangential Construction Kernel
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {δ s t : ℝ}

lemma measurable (hd : δ ∈ Ioo 0 π) (t : ℝ) : Measurable (Function.uncurry (kernel δ t)) :=
  measurable_of_tendsto_metrizable (fun n => measurable_pair (trunc hd n) t)
    (tendsto_pi_nhds.mpr fun p => kernel_limit hd t p.1 p.2)

lemma row (hd : δ ∈ Ioo 0 π) (t : ℝ) (x : Plane) : Measurable (kernel δ t x) :=
  measurable_of_tendsto_metrizable (fun n => measurable_row (trunc hd n) t x)
    (tendsto_pi_nhds.mpr fun y => kernel_limit hd t x y)

lemma pos (δ : ℝ) (ht : 0 < t) (x y : Plane) : 0 ≤ kernel δ t x y :=
  mul_nonneg (gauss_pos ht _ _) measureReal_nonneg

lemma upper (δ : ℝ) (ht : 0 < t) (x y : Plane) : kernel δ t x y ≤ gauss t x y := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  exact mul_le_of_le_one_right (gauss_pos ht x y) measureReal_le_one

lemma uniform (δ : ℝ) (ht : 0 < t) (x y : Plane) : kernel δ t x y ≤ 1/(4*π*t) :=
  (upper δ ht x y).trans ((le_norm_self _).trans (gauss_upper ht x y))

lemma integrable (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (x : Plane) :
    Integrable (kernel δ t x) volume := by
  apply (gauss_int ht x).mono' (row hd t x).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (pos δ ht x y)]
  exact upper δ ht x y

lemma product_int (hd : δ ∈ Ioo 0 π) (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    Integrable (fun z => kernel δ s x z * kernel δ t y z) volume := by
  apply ((gauss_int hs x).mul_const (1/(4*π*t))).mono'
    ((row hd s x).mul (row hd t y)).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (pos δ hs x z) (pos δ ht y z))]
  exact mul_le_mul (upper δ hs x z) (uniform δ ht y z) (pos δ ht y z) (gauss_pos hs x z)

lemma symm (hd : δ ∈ Ioo 0 π) (t : ℝ) (x y : Plane) : kernel δ t x y = kernel δ t y x :=
  tendsto_nhds_unique (kernel_limit hd t x y) ((kernel_limit hd t y x).congr'
    (Eventually.of_forall fun n => killed_symm (trunc hd n) t y x))

lemma off (δ t : ℝ) (x y : Plane) (hy : y ∉ cone δ) : kernel δ t x y = 0 := by
  have he : stays δ t x y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have hz : pin (planar p) endpoint = 0 := by
      change planar p endpoint - (1:ℝ) • planar p endpoint = 0
      simp
    have h := hp endpoint
    rw [walk,hz,smul_zero,add_zero,show endpoint.val = 1 from rfl,one_smul,add_comm,
      sub_add_cancel] at h
    exact hy h
  simp [kernel,he]

theorem semigroup (hd : δ ∈ Ioo 0 π) (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    (∫ z, kernel δ s x z * kernel δ t y z) = kernel δ (s+t) x y := by
  have hl : Tendsto (fun n => ∫ z, killed (trunc hd n) s x z * killed (trunc hd n) t y z)
      atTop (𝓝 (∫ z, kernel δ s x z * kernel δ t y z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => gauss s x z * (1/(4*π*t)))
      (fun n => (row_mul (trunc hd n) hs ht x y).aestronglyMeasurable)
      ((gauss_int hs x).mul_const _)
    · intro n
      filter_upwards with z
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ killed (trunc hd n) s x z from
        mul_nonneg (gauss_pos hs x z) measureReal_nonneg)]
      exact mul_le_mul (dominates _ hs _ _) (Kernel.upper _ ht _ _) (norm_nonneg _)
        (gauss_pos hs x z)
    · exact Eventually.of_forall fun z => (kernel_limit hd s x z).mul (kernel_limit hd t y z)
  exact tendsto_nhds_unique hl ((kernel_limit hd (s+t) x y).congr'
    (Eventually.of_forall fun n => (Kernel.reproduces (trunc hd n) s hs t ht x y).symm))

end CornerRate.Sector
end Polygon
