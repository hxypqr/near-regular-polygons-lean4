import Polygon.TailPhysicalSpace

/-! A local, weak heat equation. Every test vector and every row
belongs to the existing energy space of zero boundary data. The
initial-value condition is imposed separately for each test vector. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace

structure Flow (K : Body) where
  row : ℝ → Plane → H K
  weakHeat : ∀ v : H K, ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => ⟪embed K v, embed K (row s x)⟫) (-⟪v,row t x⟫) t
  initial : ∀ v : H K, ∀ᵐ x ∂(volume : Measure Plane),
    Tendsto (fun t => ⟪embed K v, embed K (row t x)⟫)
      (𝓝[>] (0:ℝ)) (𝓝 (embed K v x))

lemma exponential {f : ℝ → ℝ} {l z : ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt f (-(l * f t)) t)
    (hi : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z)) {t : ℝ} (ht : 0 < t) :
    f t = exp (-t*l) * z := by
  let g := fun s => exp (s*l) * f s
  have hg (s : ℝ) (hs : 0 < s) : HasDerivAt g 0 s := by
    have h := (((hasDerivAt_id' s).mul_const l).exp).fun_mul (hd s hs)
    have he : exp (s*l) * (1*l) * f s + exp (s*l) * -(l*f s) = 0 := by ring
    rw [he] at h
    exact h
  have he (s : ℝ) (hs : 0 < s) : g s = g t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hg r hr).deriv) hs ht
  have hlim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have hl : Tendsto (fun s => exp (s*l)) (𝓝[>] (0:ℝ)) (𝓝 (exp (0*l))) :=
      (show Continuous (fun s => exp (s*l)) by fun_prop).continuousWithinAt
    simpa only [zero_mul,exp_zero,one_mul] using hl.mul hi
  have hz : g t = z := tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using he s hs))
  rw [← hz,neg_mul,exp_neg]
  exact (inv_mul_cancel_left₀ (exp_pos (t*l)).ne' (f t)).symm

variable {K : Body}

lemma factor (x y l : ℝ) (hl : 0 ≤ l) :
    (l*y)*x = (√l*x)*(√l*y) := by
  rw [mul_mul_mul_comm (√l) x (√l),mul_self_sqrt hl]
  ring

set_option maxHeartbeats 1100000 in
lemma mass_parseval (v w : H K) :
    HasSum (fun j => ⟪e K j,embed K v⟫ * ⟪e K j,embed K w⟫)
      ⟪embed K v,embed K w⟫ := by
  have h := (innerSL ℝ (embed K v)).hasSum ((embed K).hasSum ((b K).hasSum_repr w))
  refine h.congr_fun fun j => ?_
  rw [HilbertBasis.repr_apply_apply,weak,map_smul,innerSL_apply_apply,real_inner_smul_right,
    e,real_inner_smul_left,real_inner_smul_left,real_inner_comm (embed K v) (embed K (b K j))]
  first
  | exact factor _ _ _ (eigen_nonneg K j)
  | exact (factor _ _ _ (eigen_nonneg K j)).symm

set_option maxHeartbeats 650000 in
lemma Flow.coefficients (F : Flow K) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ j, ∀ t : ℝ, 0 < t →
      ⟪e K j, embed K (F.row t x)⟫ = exp (-t * eigen K j) * e K j x := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [F.weakHeat (b K j),F.initial (b K j),
    Lp.coeFn_smul (√(eigen K j)) (embed K (b K j))] with x hd hi he
  intro t ht
  simp_rw [weak] at hd
  have h := exponential hd hi ht
  rw [e,real_inner_smul_left,he,Pi.smul_apply,smul_eq_mul,h]
  ring

end Polygon.CornerRate.Kernel
