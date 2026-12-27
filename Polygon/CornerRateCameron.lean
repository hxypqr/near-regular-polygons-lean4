import Polygon.CornerRateBrownian

/-! On the span of evaluations, Wiener covariance is exactly
the L² product of interval indicators. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

abbrev H := Lp Plane 2 (volume : Measure ℝ)
abbrev A := BridgePath →L[ℝ] ℝ
abbrev J := H × A

def step (t : Motion.Time) (v : Plane) : H :=
  indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := t.val)) (by simp [Real.volume_Ioc]) v

def observe (t : Motion.Time) (v : Plane) : A :=
  (InnerProductSpace.toDual ℝ Plane v).comp (Motion.evalAt t)

def graph : Submodule ℝ J :=
  Submodule.span ℝ {p | ∃ t v, p = (step t v,observe t v)}

def Kernel (μ : Measure BridgePath) : Prop :=
  ∀ t v s w, cov[observe t v,observe s w; μ] = (min t s).val * ⟪v,w⟫

lemma product (t s : Motion.Time) (v w : Plane) :
    ⟪step t v,step s w⟫ = (min t s).val * ⟪v,w⟫ := by
  rw [step,step,L2.inner_indicatorConstLp_indicatorConstLp _ _ (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc]),Ioc_inter_Ioc,max_self,
    Real.volume_real_Ioc,sub_zero, max_eq_left (le_min t.property.1 s.property.1)]
  rfl

variable {μ : Measure BridgePath} [IsGaussian μ]

lemma pairing (hk : Kernel μ) {x y : J} (hx : x ∈ graph) (hy : y ∈ graph) :
    cov[x.2,y.2; μ] = ⟪x.1,y.1⟫ := by
  have hm (a : A) : MemLp a 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map a).memLp_two
  unfold graph at hx hy
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨t,v,rfl⟩ := hx
    obtain ⟨s,w,rfl⟩ := hy
    exact (hk _ _ _ _).trans (product t s v w).symm
  | zero_left => simp [covariance]
  | zero_right => simp [covariance]
  | add_left x y z _ _ _ h k =>
    change cov[(⇑x.2 + ⇑y.2),z.2; μ] = ⟪x.1+y.1,z.1⟫
    rw [covariance_add_left (hm _) (hm _) (hm _),h,k,inner_add_left]
  | add_right x y z _ _ _ h k =>
    change cov[x.2,(⇑y.2 + ⇑z.2); μ] = ⟪x.1,y.1+z.1⟫
    rw [covariance_add_right (hm _) (hm _) (hm _),h,k,inner_add_right]
  | smul_left r x y _ _ h =>
    change cov[(r • ⇑x.2),y.2; μ] = ⟪r • x.1,y.1⟫
    rw [covariance_smul_left,h,real_inner_smul_left]
  | smul_right r x y _ _ h =>
    change cov[x.2,(r • ⇑y.2); μ] = ⟪x.1,r • y.1⟫
    rw [covariance_smul_right,h,real_inner_smul_right]

end Polygon.CornerRate.Cameron
