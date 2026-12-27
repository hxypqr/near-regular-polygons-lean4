import Polygon.CornerRateKernelEndpoint
import Polygon.StrictGreen

/-! # Gaussian moment identities on the physical plane

The covariance identity of the Wiener endpoint evaluates arbitrary
quadratic forms, including the second differential of a test function. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel.Free
open Set Filter Topology Real MeasureTheory ProbabilityTheory Construction Motion
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def V (p : Construction.Pair) := planar p endpoint

lemma measurable_V : Measurable V :=
  (evalAt endpoint).continuous.measurable.comp standard_raw.measurable

lemma gaussian_V : HasGaussianLaw V standard := standard_raw.gaussian.map (evalAt endpoint)

lemma second_integrable : Integrable (fun p => ‖V p‖^2) standard :=
  gaussian_V.memLp_two.integrable_norm_pow (by norm_num)

lemma mean (A : Plane →L[ℝ] ℝ) : (∫ p, A (V p) ∂standard) = 0 := by
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective A
  exact standard_raw.centered v endpoint

private lemma mul_V (a : Plane) : Integrable (fun p => ⟪a,V p⟫ • V p) standard := by
  have hm : MemLp (fun p => ⟪a,V p⟫) 2 standard :=
    (gaussian_V.map (InnerProductSpace.toDual ℝ Plane a)).memLp_two
  exact memLp_one_iff_integrable.mp (gaussian_V.memLp_two.smul hm)

private lemma moment (A : Plane →L[ℝ] ℝ) (a : Plane) :
    (∫ p, A (⟪a,V p⟫ • V p) ∂standard) = A a := by
  rw [A.integral_comp_comm (mul_V a)]
  have h : (∫ p, ⟪a,V p⟫ • V p ∂standard) = a := by
    simpa only [V,min_self,show endpoint.val = 1 from rfl,one_smul] using
      standard_raw.second a endpoint endpoint
  rw [h]

private lemma decompose (v : Plane) :
    ⟪Strict.axis 0,v⟫ • Strict.axis 0 + ⟪Strict.axis 1,v⟫ • Strict.axis 1 = v := by
  ext i
  fin_cases i <;> simp [Strict.axis,EuclideanSpace.inner_single_left]

lemma quadratic (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    (∫ p, B (V p) (V p) ∂standard) = B (Strict.axis 0) (Strict.axis 0) +
      B (Strict.axis 1) (Strict.axis 1) := by
  let A (i : Fin 2) := B.flip (Strict.axis i)
  have he (v : Plane) : B v v = A 0 (⟪Strict.axis 0,v⟫ • v) +
      A 1 (⟪Strict.axis 1,v⟫ • v) := by
    rw [map_smul,map_smul]
    change B v v = ⟪Strict.axis 0,v⟫ • B v (Strict.axis 0) +
      ⟪Strict.axis 1,v⟫ • B v (Strict.axis 1)
    rw [← map_smul,← map_smul,← map_add,decompose]
  have hi (i : Fin 2) : Integrable (fun p => A i (⟪Strict.axis i,V p⟫ • V p)) standard :=
    (A i).integrable_comp (mul_V _)
  conv_lhs => simp only [he]
  rw [integral_add (hi 0) (hi 1),moment,moment]
  rfl

lemma scale (g : Plane → ℝ) (hg : Measurable g) (x : Plane) {h : ℝ} (hh : 0 < h) :
    (∫ y, exp (-(dist x y)^2/(4*h))/(4*π*h)*g y) =
      ∫ p, g (x + √(2*h) • V p) ∂standard := by
  have hm : Measurable (fun v : Plane => g (x + √(2*h) • v)) := by fun_prop
  rw [← integral_map measurable_V.aemeasurable hm.aestronglyMeasurable]
  delta V
  rw [endpoint_integral _ hm]
  let F := fun y => exp (-(dist x y)^2/(4*h))/(4*π*h)*g y
  have h₁ : 0 < 2*h := by positivity
  have h₂ : 0 < √(2*h) := by positivity
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun y => F (x + y)) √(2*h) (hR := h₂.le)
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,sq_sqrt h₁.le,
    integral_add_left_eq_self] at he
  calc
    _ = 2*h * ∫ v : Plane, F (x + √(2*h) • v) := by
      rw [he,mul_inv_cancel_left₀ h₁.ne']
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hd : dist x (x + √(2*h) • v) = √(2*h) * ‖v‖ := by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h₂.le]
      have hx : -(dist x (x + √(2*h) • v))^2 / (4*h) = -(‖v‖^2)/2 := by
        rw [hd,mul_pow,sq_sqrt h₁.le]
        field_simp
        ring
      dsimp only [F]
      rw [hx]
      field_simp
      ring

end CornerRate.Kernel.Free
end Polygon
