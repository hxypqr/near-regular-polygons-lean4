import Polygon.CapacityFactory
import Polygon.CapacityStrictGradient

/-! Product estimates on the actual Dirichlet domain. The Lipschitz
bound is only used inside the ambient body. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter MeasureTheory Set Topology Metric
open scoped NNReal ContDiff

variable {A : Body} [CompactSpace A.pts] (D : Factory A) {t : C(A.pts,ℝ)} {L : ℝ≥0} {ε : ℝ}

lemma vector_estimate {u g : Plane → ℝ} (hu' : ∀ x ∈ A.pts, u x = 1)
    (he : ∀ x : A.pts, dist (g x) (t x) ≤ ε) (M : Multiplier (u*g)) (w : space A) :
    ‖M.vector w.val - D.T t w.val‖ ≤ ε * ‖w.val‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (M.vector w.val) (D.T t w.val),
    M.vector_eq w.val,D.pointwise t w.val,Strict.vanish_grad (pair_mem w)] with x hx hy hz hw
  rw [hx,Pi.sub_apply,hy,hz,← sub_smul,norm_smul]
  by_cases h : x ∈ interior A.pts
  · have hh : D.e x = ⟨x,interior_subset h⟩ := D.fixed ⟨x,interior_subset h⟩
    rw [hh,Pi.mul_apply,hu' x (interior_subset h),one_mul,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (he ⟨x,interior_subset h⟩) (norm_nonneg _)
  rw [show w.val x = 0 from hw h,norm_zero,mul_zero,mul_zero]

omit [CompactSpace A.pts] in
lemma deriv_estimate {u g : Plane → ℝ} (hu' : ∀ x ∈ A.pts, u x = 1)
    (hl : LipschitzWith L g) (M : Multiplier (u*g)) (w : space A) :
    ‖M.deriv (inclusion A w)‖ ≤ L * ‖inclusion A w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.deriv_eq (inclusion A w),Strict.vanish (pair_mem w)] with x hx hz
  rw [hx,norm_smul,mul_comm]
  by_cases h : x ∈ interior A.pts
  · have hg : u*g =ᶠ[𝓝 x] g := by
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
      rw [Pi.mul_apply,hu' y hy,one_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Strict.grad,LinearIsometryEquiv.norm_map,hg.fderiv_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hl
  rw [show inclusion A w x = 0 from hz h,norm_zero,mul_zero,mul_zero]

theorem product_estimate {g : Plane → ℝ} (hc : ContDiff ℝ ∞ g)
    (hl : LipschitzWith L g) (he : ∀ x : A.pts, dist (g x) (t x) ≤ ε)
    (w : space A) :
    ∃ v : space A, (∀ᵐ x ∂volume, inclusion A v x = g x * inclusion A w x) ∧
      ‖v.val - D.T t w.val‖ ≤ ε * ‖w‖ + L * ‖inclusion A w‖ := by
  obtain ⟨u,hu,hu'⟩ := plateau A
  have hf : Trials.Smooth (u*g) := ⟨hu.cd.mul hc,hu.cp.mul_right⟩
  obtain ⟨M⟩ := multiplier hf
  refine ⟨M.mult hf A w,?_,?_⟩
  · have hm := congrArg Prod.fst (M.mult_pair hf w)
    change inclusion A _ = M.scalar (inclusion A w) at hm
    rw [hm]
    filter_upwards [M.scalar_eq (inclusion A w),Strict.vanish (pair_mem w)] with x hx hz
    rw [hx,Pi.mul_apply]
    by_cases h : x ∈ interior A.pts
    · rw [hu' x (interior_subset h),one_mul]
    rw [show inclusion A w x = 0 from hz h,mul_zero,mul_zero]
  change ‖M.vector w.val + M.deriv (inclusion A w) - D.T t w.val‖ ≤ _
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (vector_estimate D hu' he M w)
    (deriv_estimate hu' hl M w))

end Polygon.Capacity.Dirichlet
