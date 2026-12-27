import Polygon.BridgeFourUpper

/-! # Unit projections of four independent scalar paths

Plane rotations act on the full Banach space of continuous paths. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CornerRate Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

def mix (a b : ℝ) (p : Construction.Pair) := a • p.1 + b • p.2

lemma mix_law {a b : ℝ} (h : a^2+b^2 = 1) :
    MeasurePreserving (mix a b) standard standardReal := by
  have h₁ : -1 ≤ a := by nlinarith [sq_nonneg b]
  have h₂ : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hs : sin (arccos a) = |b| := by
    rw [sin_arccos, show 1-a^2 = b^2 by linarith, sqrt_sq_eq_abs]
  obtain ⟨θ,hc,hs'⟩ : ∃ θ, cos θ = a ∧ sin θ = b := by
    rcases le_total 0 b with h|h
    · exact ⟨arccos a,cos_arccos h₁ h₂,hs.trans (abs_of_nonneg h)⟩
    exact ⟨-arccos a,by rw [cos_neg,cos_arccos h₁ h₂],
      by rw [sin_neg,hs,abs_of_nonpos h,neg_neg]⟩
  let R : Construction.Pair →L[ℝ] Construction.Pair := ContinuousLinearMap.rotation θ
  have hr : MeasurePreserving R standard standard :=
    ⟨R.measurable,IsGaussian.map_rotation_eq_self standardReal_spec.mean_path _⟩
  have he : mix a b = Prod.fst ∘ R := by
    funext p
    simp only [mix, R, Function.comp_apply, ContinuousLinearMap.rotation_apply,hc,hs']
  rw [he]
  exact (measurePreserving_fst (μ := standardReal) (ν := standardReal)).comp hr

lemma split_unit (v : Plane) :
    ∃ f : Construction.Pair → RPath, MeasurePreserving f standard standardReal ∧
      ∀ p t, ⟪v,planar p t⟫ = ‖v‖ * f p t := by
  by_cases h : v = 0
  · exact ⟨Prod.fst,measurePreserving_fst,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  have hq : (v 0)^2 + (v 1)^2 = ‖v‖^2 := by
    simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  have hu : (v 0 / ‖v‖)^2 + (v 1 / ‖v‖)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,hq,div_self (pow_ne_zero _ hn)]
  refine ⟨_,mix_law hu,?_⟩
  intro p t
  simp only [planar_apply,xy_inner,mix,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  field_simp

def four (p : Sample) (t : Time) : Ambient := WithLp.toLp 2 (planar p.1 t, planar p.2 t)

theorem projection (u : Ambient) (hu : ‖u‖ = 1) :
    ∃ f : Sample → RPath, MeasurePreserving f law standardReal ∧
      ∀ p t, ⟪u,four p t⟫ = f p t := by
  obtain ⟨f,hf,h₁⟩ := split_unit u.fst
  obtain ⟨g,hg,h₂⟩ := split_unit u.snd
  have hb : ‖u.fst‖^2 + ‖u.snd‖^2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2,hu,one_pow]
  refine ⟨_,(mix_law hb).comp (hf.prod hg),?_⟩
  intro p t
  change ⟪u,four p t⟫ = mix ‖u.fst‖ ‖u.snd‖ (f p.1,g p.2) t
  rw [WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (h₁ p.1 t) (h₂ p.2 t)

end Polygon.Hinge.Tent.FourBridge
