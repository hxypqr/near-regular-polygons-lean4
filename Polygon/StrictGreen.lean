import Polygon.StrictRayleigh

/-! Green's formula for Dirichlet pairs against compactly supported
smooth test functions on the plane. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1
def D (i : Fin 2) (u : Plane → ℝ) (x : Plane) := fderiv ℝ u x (axis i)
def lap (u : Plane → ℝ) := D 0 (D 0 u) + D 1 (D 1 u)

variable {u v : Plane → ℝ} {K : Body} {z : Pair}

lemma D_smooth (hu : Trials.Smooth u) (i : Fin 2) : Trials.Smooth (D i u) :=
  ⟨(hu.cd.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const,
    (hu.cp.fderiv ℝ).comp_left (g:=fun L : Plane →L[ℝ] ℝ => L (axis i)) (by simp)⟩

lemma lap_smooth (hu : Trials.Smooth u) : Trials.Smooth (lap u) := by
  have h₀ := D_smooth (D_smooth hu 0) 0
  have h₁ := D_smooth (D_smooth hu 1) 1
  exact ⟨h₀.cd.add h₁.cd,h₀.cp.add h₁.cp⟩

lemma grad_component (u : Plane → ℝ) (x : Plane) (i : Fin 2) : grad u x i = D i u x := by
  have h : inner ℝ (grad u x) (axis i) = D i u x := by
    rw [← InnerProductSpace.toDual_apply_apply,grad,LinearIsometryEquiv.apply_symm_apply]
    rfl
  simpa [axis, EuclideanSpace.inner_single_right] using h

lemma smooth_mul_integrable (hu : Trials.Smooth u) (hv : Trials.Smooth v) :
    Integrable (fun x => u x * v x) :=
  (hu.cd.continuous.mul hv.cd.continuous).integrable_of_hasCompactSupport
    (show HasCompactSupport (u*v) from hu.cp.mul_right)

lemma int_by_parts (hu : Trials.Smooth u) (hv : Trials.Smooth v) (i : Fin 2) :
    (∫ x, D i u x * D i v x) = - ∫ x, u x * D i (D i v) x := by
  have h := D_smooth hv i
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (smooth_mul_integrable (D_smooth hu i) h)
    (smooth_mul_integrable hu (D_smooth h i))
    (smooth_mul_integrable hu h)
    (fun x _ => hu.cd.differentiable (by simp) x)
    (fun x _ => h.cd.differentiable (by simp) x)
  apply neg_injective
  rw [neg_neg]
  exact he.symm

lemma mass_inner (hu : Trials.Smooth u) (hv : Trials.Smooth v) :
    inner ℝ (pair hu).1 (pair hv).1 = ∫ x, u x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalar_mem hu).coeFn_toLp,(scalar_mem hv).coeFn_toLp] with y h₁ h₂
  change inner ℝ ((scalar_mem hu).toLp _ y) ((scalar_mem hv).toLp _ y) = _
  rw [h₁,h₂,Real.inner_apply,mul_comm]

lemma green_smooth (hu : Trials.Smooth u) (hv : Trials.Smooth v) :
    inner ℝ (pair hu).2 (pair hv).2 = -inner ℝ (pair hu).1 (pair (lap_smooth hv)).1 := by
  have h i := smooth_mul_integrable (D_smooth hu i) (D_smooth hv i)
  have h' i := smooth_mul_integrable hu (D_smooth (D_smooth hv i) i)
  rw [mass_inner,L2.inner_def]
  calc
    _ = ∫ x, D 0 u x * D 0 v x + D 1 u x * D 1 v x := by
      apply integral_congr_ae
      filter_upwards [(vector_mem hu).coeFn_toLp,(vector_mem hv).coeFn_toLp] with y h₁ h₂
      change inner ℝ ((vector_mem hu).toLp _ y) ((vector_mem hv).toLp _ y) = _
      rw [h₁,h₂,PiLp.inner_apply,Fin.sum_univ_two]
      simp only [Real.inner_apply,grad_component]
    _ = _ := by
      simp only [lap,Pi.add_apply,mul_add]
      rw [integral_add (h 0) (h 1),integral_add (h' 0) (h' 1),
        int_by_parts hu hv,int_by_parts hu hv]
      ring

lemma green (hz : z ∈ H0 K) (hv : Trials.Smooth v) :
    inner ℝ z.2 (pair hv).2 = -inner ℝ z.1 (pair (lap_smooth hv)).1 := by
  have hc : IsClosed {w : Pair | inner ℝ w.2 (pair hv).2 =
      -inner ℝ w.1 (pair (lap_smooth hv)).1} := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s:=(tests K : Set Pair)) ?_ hc hz
  rintro _ ⟨u,hu,_,rfl⟩
  exact green_smooth hu hv

end Polygon.Strict
