import Polygon.CapacityWeakProduct
import Polygon.CornerRateAreaResults

/-! A unit-height test on the missing ball with a scale-independent
bound for h times its first derivative. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set
open scoped ContDiff

structure Test (c : Plane) (h C : ℝ) (f : Plane → ℝ) : Prop where
  smooth : Trials.Smooth f
  inside : ∀ x ∈ closedBall c h, f x = 1
  size : ∀ x, ‖f x‖ ≤ 1
  grad : ∀ x, ‖Strict.grad f x‖ ≤ C / h
  support : tsupport f ⊆ closedBall c (2*h)

theorem tests :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Plane, ∀ h : ℝ, 0 < h → ∃ f, Test c h C f := by
  let b : ContDiffBump (0:Plane) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : Trials.Smooth b := ⟨b.contDiff,b.hasCompactSupport⟩
  obtain ⟨C,hC,hb'⟩ := bounded_compact (hb.cd.continuous_fderiv (by simp)) (hb.cp.fderiv ℝ)
  refine ⟨C,hC,fun c h hh => ?_⟩
  let F := fun x : Plane => h⁻¹ • (x-c)
  have hF : ContDiff ℝ ∞ F := (contDiff_id.sub contDiff_const).const_smul _
  have hD (x : Plane) : dist (F x) 0 = dist x c / h := by
    rw [dist_zero_right,show F x = h⁻¹ • (x-c) from rfl,norm_smul,
      Real.norm_of_nonneg (by positivity),dist_eq_norm,div_eq_inv_mul]
  have hs : tsupport (fun x => b (F x)) ⊆ closedBall c (2*h) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hnot
    have he : b.rOut ≤ dist (F x) 0 := by
      rw [hD,le_div_iff₀ hh]
      exact le_of_not_gt fun h' => hnot (mem_closedBall.mpr h'.le)
    exact hx (b.zero_of_le_dist he)
  refine ⟨fun x => b (F x),⟨hb.cd.comp hF,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs⟩,?_,?_,?_,hs⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,hD,div_le_iff₀ hh,show b.rIn = 1 from rfl,one_mul]
    exact mem_closedBall.mp hx
  · intro x
    rw [Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  intro x
  have he : HasFDerivAt F (h⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_sub_const (𝕜:=ℝ) (x:=x) c).const_smul (h⁻¹)
  have h₁ := (hb.cd.differentiable (by simp) (F x)).hasFDerivAt.comp x he
  rw [Strict.grad,LinearIsometryEquiv.norm_map,show fderiv ℝ (fun x => b (F x)) x = _
    from h₁.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity),ContinuousLinearMap.norm_id,mul_one,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hb' _) (by positivity)

lemma ball_area (c : Plane) {h : ℝ} (hh : 0 < h) :
    volume.real (closedBall c (2*h)) = 4*π*h^2 := by
  rw [Measure.real,EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

end Polygon.Sharp.Truncate

