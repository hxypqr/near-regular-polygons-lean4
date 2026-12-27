import Polygon.CornerRateKernelReproduces
import Polygon.CornerRateKernelSymmetry

/-! # The free Gaussian and its action on integrable functions -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def gauss (h : ℝ) (x y : Plane) : ℝ := exp (-(dist x y)^2/(4*h))/(4*π*h)
def mean (h : ℝ) (f : Plane → ℝ) (x : Plane) := ∫ y, gauss h x y * f y

variable {h : ℝ} {f g : Plane → ℝ}

lemma gauss_pos (hh : 0 < h) (x y : Plane) : 0 ≤ gauss h x y := by
  unfold gauss
  positivity

lemma gauss_upper (hh : 0 < h) (x y : Plane) : ‖gauss h x y‖ ≤ 1/(4*π*h) := by
  rw [Real.norm_of_nonneg (gauss_pos hh x y)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

lemma dominates (K : Body) (hh : 0 < h) (x y : Plane) : killed K h x y ≤ gauss h x y := by
  haveI := Construction.standard_raw.gaussian.isProbabilityMeasure
  exact mul_le_of_le_one_right (gauss_pos hh x y) (by simp)

lemma gauss_mass (hh : 0 < h) (x : Plane) : (∫ y, gauss h x y) = 1 := by
  have he : (∫ z : Plane, exp (-(‖z‖^2))/π) = 1 := by
    rw [integral_div]
    have ht : (∫ z : Plane, exp (-(‖z‖^2))) = π := by
      simpa [Plane, finrank_euclideanSpace] using
        (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) zero_lt_one)
    rw [ht,div_self pi_pos.ne']
  have hp : 0 < 4*h := by positivity
  have hz := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun z => gauss h x (x + z)) √(4*h) (hR := by positivity)
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,sq_sqrt hp.le,
    integral_add_left_eq_self] at hz
  calc
    _ = 4*h * ∫ v : Plane, gauss h x (x + √(4*h) • v) := by
      rw [hz,mul_inv_cancel_left₀ hp.ne']
    _ = _ := by
      rw [← integral_const_mul,← he]
      apply integral_congr_ae
      filter_upwards with v
      have hd : dist x (x + √(4*h) • v) = √(4*h) * ‖v‖ := by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_of_nonneg (by positivity)]
      have hx : -(dist x (x + √(4*h) • v))^2 / (4*h) = -(‖v‖^2) := by
        rw [hd,mul_pow,sq_sqrt hp.le]
        field_simp
      unfold gauss
      rw [hx]
      field_simp

lemma gauss_int (hh : 0 < h) (x : Plane) : Integrable (gauss h x) volume :=
  by
    by_contra hn
    have he := integral_undef hn
    rw [gauss_mass hh x] at he
    norm_num at he

lemma gauss_pair (hh : 0 < h) (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun p : Plane × Plane => f p.1 * (gauss h p.1 p.2 * g p.2))
      (volume.prod volume) := by
  have hm : Measurable (fun p : Plane × Plane => gauss h p.1 p.2) := by
    unfold gauss
    fun_prop
  refine ((hf.norm.mul_prod hg.norm).mul_const (1/(4*π*h))).mono'
    (hf.aestronglyMeasurable.comp_fst.mul
      (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)) ?_
  filter_upwards with p
  rw [norm_mul,norm_mul,mul_comm ‖gauss h p.1 p.2‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (gauss_upper hh _ _) (by positivity)

lemma mean_int (hh : 0 < h) (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x => f x * mean h g x) volume := by
  simpa only [mean,integral_const_mul] using (gauss_pair hh hf hg).integral_prod_left

lemma mean_swap (hh : 0 < h) (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x, f x * mean h g x) = ∫ y, g y * mean h f y := by
  have he := integral_integral_swap (f := fun x y => f x * (gauss h x y * g y)) (gauss_pair hh hf hg)
  simp only [integral_const_mul] at he
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold mean
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold gauss
  rw [dist_comm x y]
  ring

end Polygon.CornerRate.Kernel
