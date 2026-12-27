import Polygon.BridgeFourExcursion

/-! # Endpoint angle for a three-dimensional radial bridge

The fixed starting direction is the first axis. At height ε, the cosine
of the angle between the endpoints has density proportional to exp(ε²x)
on [-1,1]. The meridian is fixed because the transverse law is isotropic. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Filter Topology Metric Real CornerRate Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

def clip (x : ℝ) := max (-1) (min 1 x)
def cosine (ε r : ℝ) :=
  if ε = 0 then clip (2*r-1) else
    clip (log (1+r*(exp (2*ε^2)-1)) / ε^2 - 1)

def axis : Space := WithLp.toLp 2 (1,0)
def point (x : ℝ) : Space := WithLp.toLp 2 (x,√(1-x^2) • Construction.basis 0)
def direction (ε : ℝ) (p : Ω) : Space := point (cosine ε p.2)

lemma cosine_range (ε r : ℝ) : cosine ε r ∈ Icc (-1) 1 := by
  have h (x : ℝ) : clip x ∈ Icc (-1) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  unfold cosine
  split <;> apply h

lemma cosine_meas (ε : ℝ) : Measurable (cosine ε) := by
  unfold cosine clip
  by_cases h : ε = 0 <;> simp only [h,↓reduceIte] <;> fun_prop

lemma axis_norm : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [axis]
  nlinarith [norm_nonneg axis]

lemma point_norm {x : ℝ} (hx : x ∈ Icc (-1) 1) : ‖point x‖ = 1 := by
  have h : ‖point x‖^2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖^2 + ‖√(1-x^2) • Construction.basis 0‖^2 = 1
    have hb : ‖Construction.basis 0‖ = 1 := by simp [Construction.basis]
    rw [norm_smul,hb,mul_one,Real.norm_eq_abs,sq_abs,Real.norm_eq_abs,sq_abs,
      sq_sqrt (by nlinarith [hx.1,hx.2])]
    ring
  nlinarith [norm_nonneg (point x)]

lemma point_continuous : Continuous point := by
  have h : Continuous (fun x : ℝ => (x,√(1-x^2) • Construction.basis 0)) := by fun_prop
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).symm.continuous.comp h

lemma direction_meas (ε : ℝ) :
    @Measurable Ω (Space × C(Time,Space)) _ (borel _)
      (fun p => (direction ε p,Z p.1)) := by
  letI : MeasurableSpace Space := borel _
  letI : BorelSpace Space := ⟨rfl⟩
  letI : MeasurableSpace C(Time,Space) := borel _
  letI : BorelSpace C(Time,Space) := ⟨rfl⟩
  rw [← BorelSpace.measurable_eq (α := Space × C(Time,Space))]
  exact (point_continuous.measurable.comp ((cosine_meas ε).comp measurable_snd)).prodMk
    (Z_continuous.measurable.comp measurable_fst)

def reflect (p : Ω) : Ω := (((-p.1.1.1,p.1.1.2),p.1.2),p.2)

lemma neg_preserving : MeasurePreserving (fun γ : RPath => -γ) standardReal standardReal := by
  let R : Construction.Pair →L[ℝ] Construction.Pair := ContinuousLinearMap.rotation π
  have hr : MeasurePreserving R standard standard :=
    ⟨R.measurable,IsGaussian.map_rotation_eq_self standardReal_spec.mean_path _⟩
  have hp : MeasurePreserving Prod.fst standard standardReal := measurePreserving_fst
  have he : Prod.fst ∘ R = (fun γ : RPath => -γ) ∘ Prod.fst := by
    funext p
    simp [R,ContinuousLinearMap.rotation_apply]
  refine ⟨measurable_id.neg,?_⟩
  calc
    _ = standard.map (Prod.fst ∘ R) := by
      rw [he,← Measure.map_map (show Measurable (fun γ : RPath => -γ) from measurable_id.neg) measurable_fst,hp.map_eq]
    _ = _ := (hp.comp hr).map_eq

lemma reflect_preserving : MeasurePreserving reflect measure measure := by
  haveI : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure
  exact ((neg_preserving.prod (MeasurePreserving.id standardReal)).prod
    (MeasurePreserving.id standard)).prod (MeasurePreserving.id uniform)

end Polygon.Hinge.Tent.FourBridge
