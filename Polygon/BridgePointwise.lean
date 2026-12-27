import Polygon.CornerRateKernelTheorem

/-! # Pointwise spectral representatives of the Dirichlet heat kernel

Use the semigroup at a positive time to pass from almost everywhere
identities for weak modes to canonical values at every point. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Tail.Physical
open scoped RealInnerProductSpace

variable {K : Body} (D : Rows K) {s t : ℝ}

lemma row_test_swap (ht : 0 < t) {f g : Plane → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x, f x * (∫ y, killed K t x y * g y)) =
      ∫ y, g y * (∫ x, killed K t y x * f x) := by
  have hm : Measurable (fun p : Plane × Plane => killed K t p.1 p.2) := measurable_pair K t
  have hi : Integrable (fun p : Plane × Plane => f p.1 * (killed K t p.1 p.2 * g p.2))
      (volume.prod volume) := by
    refine ((hf.norm.mul_prod hg.norm).mul_const (1/(4*π*t))).mono'
      (hf.aestronglyMeasurable.comp_fst.mul
        (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)) ?_
    filter_upwards with p
    rw [norm_mul,norm_mul,mul_comm ‖killed K t p.1 p.2‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (upper K ht _ _) (by positivity)
  have he := integral_integral_swap (f := fun x y => f x * (killed K t x y * g y)) hi
  simp only [integral_const_mul] at he
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [killed_symm K t x y]
  ring

lemma e_L1 (K : Body) (j : ℕ) : Integrable (⇑(e K j)) volume := by
  apply ((embed_integrable (b K j)).const_mul (√(eigen K j))).congr
  exact (Lp.coeFn_smul (√(eigen K j)) (embed K (b K j))).symm

def Rows.coeff (j : ℕ) (t : ℝ) (x : Plane) :=
  ⟪e K j, embed K (D.row t x)⟫

lemma Rows.coeff_eq (j : ℕ) (ht : 0 < t) (x : Plane) :
    D.coeff j t x = ∫ y, killed K t x y * e K j y := by
  rw [Rows.coeff,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [D.represents t ht x] with y hy
  rw [Real.inner_apply,← hy,mul_comm]

lemma Rows.coeff_add (j : ℕ) (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    D.coeff j (s+t) x = exp (-t * eigen K j) * D.coeff j s x := by
  have h := row_test_swap (K := K) ht (e_L1 K j) (row_integrable K hs x)
  rw [D.coeff_eq j (add_pos hs ht),D.coeff_eq j hs,← integral_const_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    rw [← reproduces K _ hs _ ht]
    simp_rw [mul_comm (killed K t y _)]
    exact mul_comm _ _
  · apply integral_congr_ae
    filter_upwards [D.toFlow.coefficients] with y hy
    rw [← D.coeff_eq j ht,Rows.coeff,hy _ _ ht]
    ring

def Rows.mode (j : ℕ) (x : Plane) := exp (eigen K j) * D.coeff j 1 x

lemma Rows.pointwise (j : ℕ) (ht : 0 < t) (x : Plane) :
    D.coeff j t x = exp (-t * eigen K j) * D.mode j x := by
  have h := D.coeff_add j ht one_pos x
  rw [add_comm,D.coeff_add j one_pos ht] at h
  unfold Rows.mode
  rw [← mul_assoc,← exp_add]
  rw [neg_one_mul,exp_neg] at h
  calc
    _ = exp (eigen K j) * (exp (-t * eigen K j) * D.coeff j 1 x) := by
      rw [h,mul_inv_cancel_left₀ (exp_pos _).ne']
    _ = _ := by rw [exp_add]; ring

lemma Rows.mode_ae (j : ℕ) : D.mode j =ᵐ[volume] ⇑(e K j) := by
  filter_upwards [D.toFlow.coefficients] with x hx
  have h := D.pointwise j one_pos x
  rw [Rows.coeff,hx _ _ one_pos] at h
  exact (mul_left_cancel₀ (exp_pos _).ne' h).symm

end Polygon.CornerRate.Kernel
