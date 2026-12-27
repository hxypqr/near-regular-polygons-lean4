import Polygon.CornerRateKernelGauss

/-! # Positivity of Gaussian dissipation

Twice the loss of the quadratic pairing is the Gaussian integral of the
squared increment. The identity applies to signed data on the whole plane. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open MeasureTheory Filter

variable {h : ℝ} {f : Plane → ℝ}

lemma dissipation (hh : 0 < h) (hf : Integrable f volume)
    (hi : Integrable (fun y => f y * f y) volume) (hm : Measurable f) :
    2 * ((∫ y, f y * f y) - (∫ y, f y * mean h f y)) =
      ∫ z : Plane × Plane, gauss h z.1 z.2 * (f z.1 - f z.2)^2 ∂volume.prod volume := by
  let A := fun z : Plane × Plane => (f z.1 * f z.1) * gauss h z.1 z.2
  let P := fun z : Plane × Plane => f z.1 * (gauss h z.1 z.2 * f z.2)
  have ha (x : Plane) : (∫ y, A (x,y)) = f x * f x := by
    simp only [A,integral_const_mul,gauss_mass hh,mul_one]
  have hA : Integrable A (volume.prod volume) := by
    have hm' : Measurable A := by unfold A gauss; fun_prop
    apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun x => (gauss_int hh x).const_mul (f x * f x)),?_⟩
    apply hi.congr
    filter_upwards with x
    change f x * f x = ∫ y, ‖A (x,y)‖
    have hn (y : Plane) : 0 ≤ A (x,y) := mul_nonneg (mul_self_nonneg _) (gauss_pos hh _ _)
    simp_rw [fun y => Real.norm_of_nonneg (hn y),ha]
  have eA : (∫ z, A z ∂volume.prod volume) = ∫ x, f x * f x := by
    rw [integral_prod _ hA]
    simp_rw [ha]
  have hP : Integrable P (volume.prod volume) := gauss_pair hh hf hf
  have eP : (∫ z, P z ∂volume.prod volume) = ∫ x, f x * mean h f x := by
    rw [integral_prod _ hP]
    simp only [P,integral_const_mul,mean]
  have he (z : Plane × Plane) :
      gauss h z.1 z.2 * (f z.1 - f z.2)^2 = (A z + A z.swap) - 2 * P z := by
    have hs : gauss h z.2 z.1 = gauss h z.1 z.2 := by unfold gauss; rw [dist_comm]
    simp only [A,P,Prod.fst_swap,Prod.snd_swap,hs]
    ring
  have hA' : Integrable (fun z => A z.swap) (volume.prod volume) := hA.swap
  have hS : Integrable (fun z => A z + A z.swap) (volume.prod volume) := hA.add hA'
  simp_rw [he]
  rw [integral_sub hS (hP.const_mul 2),integral_add hA hA',integral_const_mul,
    integral_prod_swap,eA,eP]
  ring

lemma nonneg_form (hh : 0 < h) (hf : Integrable f volume)
    (hi : Integrable (fun y => f y * f y) volume) (hm : Measurable f) :
    0 ≤ (∫ y, f y * f y) - (∫ y, f y * mean h f y) := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 2)
  rw [dissipation hh hf hi hm]
  exact integral_nonneg fun _ => mul_nonneg (gauss_pos hh _ _) (sq_nonneg _)

end CornerRate.Kernel
end Polygon
