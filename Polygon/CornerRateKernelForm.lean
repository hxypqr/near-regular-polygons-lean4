import Polygon.CornerRateKernelGenerator

/-! # Testing the difference between the identity and the free heat operator -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Set Filter Topology Capacity.Dirichlet Real

variable {f g : Plane → ℝ} {h : ℝ}

lemma gauss_mul_int (hh : 0 < h) (hf : Integrable f volume) (x : Plane) :
    Integrable (fun y => gauss h x y * f y) volume := by
  apply (hf.norm.const_mul (1/(4*π*h))).mono'
    ((show Measurable (gauss h x) by unfold gauss;fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (gauss_upper hh _ _) (norm_nonneg _)

lemma mean_sub (hh : 0 < h) (hf : Integrable f volume) (hg : Integrable g volume)
    (x : Plane) : mean h (f-g) x = mean h f x - mean h g x := by
  simp only [mean,Pi.sub_apply,mul_sub]
  exact integral_sub (gauss_mul_int hh hf _) (gauss_mul_int hh hg _)

lemma cross_sq (hf : Integrable (fun x => f x * f x) volume)
    (hg : Integrable (fun x => g x * g x) volume)
    (hfg : Integrable (fun x => f x * g x) volume) :
    Integrable (fun x => (f-g) x * (f-g) x) volume ∧
    (∫ x, (f-g) x * (f-g) x) = (∫ x, f x * f x) + (∫ x, g x * g x) -
      2 * (∫ x, f x * g x) := by
  have he : (fun x => (f-g) x * (f-g) x) =
      (fun x => f x * f x + g x * g x - 2 * (f x * g x)) := by
    funext x
    rw [Pi.sub_apply]
    ring
  rw [he,integral_sub (f := fun x => f x * f x + g x * g x) (hf.add hg) (hfg.const_mul 2),integral_add hf hg,integral_const_mul]
  exact ⟨(hf.add hg).sub (hfg.const_mul _),rfl⟩

lemma cross_mean (hh : 0 < h) (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x, (f-g) x * mean h (f-g) x) =
    (∫ x, f x * mean h f x) + (∫ x, g x * mean h g x) -
      2 * (∫ x, f x * mean h g x) := by
  have he : (fun x => (f-g) x * mean h (f-g) x) =
      (fun x => f x * mean h f x + g x * mean h g x -
        (f x * mean h g x + g x * mean h f x)) := by
    funext x
    rw [Pi.sub_apply,mean_sub hh hf hg]
    ring
  have h₁ := mean_int hh hf hf
  have h₂ := mean_int hh hg hg
  have h₃ := mean_int hh hf hg
  have h₄ := mean_int hh hg hf
  rw [he,integral_sub (f := fun x => f x * mean h f x + g x * mean h g x)
    (g := fun x => f x * mean h g x + g x * mean h f x) (h₁.add h₂) (h₃.add h₄),integral_add h₁ h₂,
    integral_add h₃ h₄,mean_swap hh hg hf,two_mul]

end Polygon.CornerRate.Kernel
