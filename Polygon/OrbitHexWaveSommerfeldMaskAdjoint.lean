import Polygon.OrbitHexWaveSommerfeldKernelChain

/-! Adjoint kernel action on all ambient vectors. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k : SpatialKernel} {A : Operators Ambient}

lemma Controlled.column_pair (hk : Controlled k) (v : Ambient) (y : Plane) :
    ⟪hk.column y,v⟫_ℂ = ∫ x, Window.mirror k y x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.column_ae y] with x hx
  simp [RCLike.inner_apply,hx,Window.mirror,mul_comm]

lemma Controlled.column_mem (hk : Controlled k) (v : Ambient) :
    MemLp (fun y => ⟪hk.column y,v⟫_ℂ) 2 volume := by
  have hme : Measurable (fun y => ⟪hk.column y,v⟫_ℂ) := by
    simp_rw [←inner_conj_symm _ v]
    exact continuous_star.measurable.comp (hk.coeff_measurable v)
  obtain ⟨F,hF,hf⟩ := hk.column_bound
  apply (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr
  refine (hF.mul_const (‖v‖^2)).mono' (hme.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg ‖⟪hk.column y,v⟫_ℂ‖)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (hk.column y) v) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hf y) (sq_nonneg _)

theorem Acts.adjoint_kernel (hA : Acts k A) (hk : Controlled k) :
    Acts (mirror k) (adjoint A) := by
  intro v
  have hv := hk.column_mem v
  have he : adjoint A v = hv.toLp _ := by
    apply ext_inner_right ℂ
    intro w
    rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
    have hf := hk.fubini (f:=fun x => conj (v x)) (g:=⇑w)
      (continuous_star.measurable.comp (Lp.stronglyMeasurable v).measurable)
      (Lp.stronglyMeasurable w).measurable (Lp.memLp v).star (Lp.memLp w)
    refine (integral_congr_ae ?_).trans (hf.trans (integral_congr_ae ?_))
    · filter_upwards [hA w] with x hx
      simp [RCLike.inner_apply,hx,mul_comm]
    filter_upwards [hv.coeFn_toLp] with y hy
    rw [RCLike.inner_apply,hy,inner_conj_symm,hk.inner_column,mul_comm]
  rw [he]
  filter_upwards [hv.coeFn_toLp] with y hy using hy.trans (hk.column_pair v y)

end Polygon.Hexagon.Packet.Spectral.Window

