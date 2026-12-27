import Polygon.StrictGreen

/-! Each component of a Dirichlet vector represents the corresponding
distributional partial derivative of its scalar component. -/

noncomputable section
namespace Polygon.Strict
open Set MeasureTheory

theorem weak_partial {K : Body} {z : Pair} (hz : z ∈ H0 K)
    {g : Plane → ℝ} (hg : Trials.Smooth g) (i : Fin 2) :
    (∫ p, g p * z.2 p i) = - ∫ p, z.1 p * D i g p := by
  have hv : MemLp (fun p => g p • axis i) 2 volume :=
    (hg.cd.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (show HasCompactSupport (g • (fun _ => axis i)) from hg.cp.smul_right)
  let V : Vector := hv.toLp _
  let W : Scalar := (pair (D_smooth hg i)).1
  have hV (w : Pair) : inner ℝ w.2 V = ∫ p, g p * w.2 p i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with p hp
    change inner ℝ (w.2 p) (hv.toLp _ p) = _
    rw [hp,real_inner_smul_right]
    simp [axis,EuclideanSpace.inner_single_right]
  have hW (w : Pair) : inner ℝ w.1 W = ∫ p, w.1 p * D i g p := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(scalar_mem (D_smooth hg i)).coeFn_toLp] with p hp
    change inner ℝ (w.1 p) ((scalar_mem (D_smooth hg i)).toLp _ p) = _
    rw [hp,Real.inner_apply,mul_comm]
  rw [← hV z,← hW z]
  have hc : IsClosed {w : Pair | inner ℝ w.2 V = -inner ℝ w.1 W} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (tests K : Set Pair)) ?_ hc hz
  rintro _ ⟨u,hu,_,rfl⟩
  change inner ℝ (pair hu).2 V = -inner ℝ (pair hu).1 W
  rw [hV,show inner ℝ (pair hu).1 W = ∫ p, u p * D i g p from mass_inner hu (D_smooth hg i)]
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (smooth_mul_integrable (D_smooth hu i) hg)
    (smooth_mul_integrable hu (D_smooth hg i)) (smooth_mul_integrable hu hg)
    (fun x _ => hu.cd.differentiable (by simp) x)
    (fun x _ => hg.cd.differentiable (by simp) x)
  have he' : (∫ p, u p * D i g p) = - ∫ p, D i u p * g p := he
  rw [he',neg_neg]
  apply integral_congr_ae
  filter_upwards [(vector_mem hu).coeFn_toLp] with p hv'
  change g p * ((vector_mem hu).toLp _ p) i = _
  rw [hv',grad_component,mul_comm]

end Polygon.Strict
