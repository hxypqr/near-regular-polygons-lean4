import Polygon.CapacityLocalizedTest

/-! For smooth cutoffs the product rule gives the pointwise
remainder required by the local-test formulation. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side
open scoped Topology RealInnerProductSpace

variable {A K Q : Body} [CompactSpace A.pts]

lemma mult_scalar (D : Factory A) {u : C(A.pts,ℝ)} {f : Plane → ℝ}
    (hf : Trials.Smooth f) (he : ∀ p ∈ A.pts, f p = (u (D.e p))^2)
    (N : Multiplier f) (w : space A) :
    ∀ᵐ p ∂volume, inclusion A (N.mult hf A w) p = (u^2) (D.e p) * inclusion A w p := by
  let T := N.mult hf A
  have ht := congrArg Prod.fst (N.mult_pair hf w)
  change inclusion A (T w) = N.scalar (inclusion A w) at ht
  rw [ht]
  filter_upwards [N.scalar_eq (inclusion A w),Strict.vanish (pair_mem w)] with x hx hz
  rw [hx,ContinuousMap.pow_apply]
  by_cases h : x ∈ A.pts
  · rw [he x h]
  rw [show inclusion A w x = 0 from hz (fun hi => h (interior_subset hi)),mul_zero,mul_zero]

lemma restricted_deriv (K : Body) (M : Restriction K)
    {w : Strict.Scalar} {L : ℝ} {f : Plane → ℝ} (N : Multiplier f)
    (hg : ∀ p ∈ K.pts, ‖Strict.grad f p‖ ≤ L) (hL : 0 ≤ L) :
    ∀ᵐ p ∂volume, ‖M.op (N.deriv w) p‖ ≤ L * ‖w p‖ := by
  filter_upwards [M.acts (N.deriv w),N.deriv_eq w] with p hp hq
  rw [hp]
  by_cases h : p ∈ K.pts
  · rw [indicator_of_mem h,hq,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hg p h) (norm_nonneg _)
  rw [indicator_of_notMem h,norm_zero]
  exact mul_nonneg hL (norm_nonneg _)

lemma ae_transfer {v t g r : Strict.Vector} {b : Plane → ℝ}
    (h : v + t - g = r) (he : ∀ᵐ p ∂volume, ‖r p‖ ≤ b p) :
    ∀ᵐ p ∂volume, ‖v p + t p - g p‖ ≤ b p := by
  filter_upwards [Lp.coeFn_sub (v+t) g,Lp.coeFn_add v t,he] with p hp hq hr
  rw [← Pi.add_apply,← hq,← Pi.sub_apply,← hp,h]
  exact hr

lemma mult_gradient (M : Restriction K) (D : Factory A)
    {u : C(A.pts,ℝ)} {w l : space A} {L : ℝ} {f : Plane → ℝ}
    (hf : Trials.Smooth f) (he : ∀ p ∈ A.pts, f p = (u (D.e p))^2)
    (hg : ∀ p ∈ K.pts, ‖Strict.grad f p‖ ≤ L)
    (N : Multiplier f) (hm : N.mult hf A w - l ∈ domain A K) (hL : 0 ≤ L) :
    ∀ᵐ p ∂volume, ‖(N.mult hf A w - l).val p + M.op l.val p - M.op (D.T (u^2) w.val) p‖ ≤
      L * ‖inclusion A w p‖ := by
  let v := N.mult hf A w - l
  let g := M.op (D.T (u^2) w.val)
  have ha (p : A.pts) : (u^2) p = f p := by
    rw [he p p.property,D.fixed,ContinuousMap.pow_apply]
  have hb := vector_agrees N D.fixed ha (w := w) (D.pointwise (u^2) w.val)
  have eq : v.val + M.op l.val - g = M.op (N.deriv (inclusion A w)) := by
    rw [← M.fixes hm]
    change M.op (N.vector w.val + N.deriv (inclusion A w) - l.val) +
      M.op l.val - M.op (D.T (u^2) w.val) = _
    rw [map_sub,sub_add_cancel,map_add,hb,add_sub_cancel_left]
  exact ae_transfer (b := fun p => L * ‖inclusion A w p‖) eq
    (restricted_deriv K M (w := inclusion A w) N hg hL)

theorem smooth_localized_test (hK : K.pts ⊆ A.pts) (M : Restriction K) (D : Factory A)
    {s : Set Plane} {u : C(A.pts,ℝ)} {w z l : space A} {L : ℝ} {f : Plane → ℝ}
    (hw : z - w ∈ domain A K) (hw' : w ∈ domain A Q) (hf : Trials.Smooth f)
    (he : ∀ p ∈ A.pts, f p = (u (D.e p))^2)
    (hg : ∀ p ∈ K.pts, ‖Strict.grad f p‖ ≤ L)
    (hs : ∀ x ∈ interior Q.pts, x ∉ K.pts → x ∉ s → u (D.e x) = 0)
    (hl : ∀ᵐ p ∂volume, p ∉ K.pts →
      inclusion A l p = (u (D.e p))^2 * inclusion A z p) (hL : 0 ≤ L) :
    ∃ v ∈ domain A K, ∃ g : Strict.Vector,
      Principal D.e s u w.val g ∧
      ∀ᵐ p ∂volume, ‖v.val p + M.op l.val p - g p‖ ≤ L * ‖inclusion A w p‖ := by
  obtain ⟨N⟩ := multiplier hf
  have hv := mult_scalar D hf he N w
  have hm := difference_inside hK D hw hv hl
  exact ⟨_,hm,_,M.principal D hw' hs,mult_gradient M D hf he hg N hm hL⟩

end Polygon.Capacity.Dirichlet
