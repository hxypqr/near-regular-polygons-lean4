import Polygon.BridgeFourDirection

/-! # Angular disintegration at a prescribed endpoint radius

The inverse distribution function used by the concrete radial bridge
has the tilted spherical density. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

variable {n : ℕ} [NeZero n] {R : Body}

def normalizer (ε : ℝ) := exp (2*ε^2)-1
def cdf (ε x : ℝ) := (exp (ε^2*(x+1))-1)/normalizer ε
def density (ε x : ℝ) := exp (ε^2*(x+1))*ε^2 / normalizer ε

variable {ε : ℝ}

lemma normalizer_pos (he : 0 < ε) : 0 < normalizer ε :=
  sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))

lemma cdf_derivative (ε x : ℝ) : HasDerivAt (cdf ε) (density ε x) x := by
  have h := ((((hasDerivAt_id' x).add_const 1).const_mul (ε^2)).exp.sub_const 1).div_const
    (normalizer ε)
  simpa only [cdf,density,mul_one] using! h

lemma cdf_low (ε : ℝ) : cdf ε (-1) = 0 := by simp [cdf]

lemma cdf_high (he : 0 < ε) : cdf ε 1 = 1 := by
  rw [cdf,show ε^2*(1+1) = 2*ε^2 by ring]
  exact div_self (normalizer_pos he).ne'

lemma cdf_inverse (he : 0 < ε) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    cosine ε (cdf ε x) = x := by
  rw [cosine,if_neg he.ne',cdf,← normalizer,
    div_mul_cancel₀ _ (normalizer_pos he).ne',add_sub_cancel,log_exp,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 he.ne'),add_sub_cancel_right]
  exact (congrArg (max (-1)) (min_eq_right hx.2)).trans (max_eq_right hx.1)

lemma cosine_cont (he : 0 < ε) : ContinuousOn (cosine ε) (Icc 0 1) := by
  unfold cosine clip
  simp only [if_neg he.ne']
  have hp := normalizer_pos he
  unfold normalizer at hp
  fun_prop (disch := intro x hx; have := hx.1; positivity)

lemma inverse_cdf (he : 0 < ε) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    cdf ε (cosine ε r) = r := by
  have hp := normalizer_pos he
  have ha : 1 ≤ 1+r*normalizer ε := le_add_of_nonneg_right (mul_nonneg hr.1 hp.le)
  have hb : 1+r*normalizer ε ≤ exp (2*ε^2) := by
    have := mul_le_of_le_one_left hp.le hr.2
    unfold normalizer at *
    linarith
  let z := 1+r*normalizer ε
  have hz : 0 < z := one_pos.trans_le ha
  have he' : 0 < ε^2 := by positivity
  have hx : log z / ε^2 - 1 ∈ Icc (-1:ℝ) 1 := by
    constructor
    · have := div_nonneg (log_nonneg (show 1 ≤ z from ha)) he'.le
      linarith
    · have h₂ : log z / ε^2 ≤ 2 :=
        (div_le_iff₀ he').mpr ((log_le_iff_le_exp hz).mpr hb)
      linarith
  have hid : cosine ε r = log z / ε^2-1 := by
    rw [cosine,if_neg he.ne']
    exact (congrArg (max (-1)) (min_eq_right hx.2)).trans (max_eq_right hx.1)
  rw [hid,cdf,sub_add_cancel,mul_div_cancel₀ _ he'.ne',exp_log hz]
  simp [z,hp.ne']

lemma cosine_integral (he : 0 < ε) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, f (cosine ε u)) = ∫ x in (-1:ℝ)..1, f x * density ε x := by
  let g (u : ℝ) := f (cosine ε (max 0 (min 1 u)))
  have hg : Continuous g := by
    refine hf.comp ((cosine_cont he).comp_continuous (by fun_prop) ?_)
    intro u
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hd : Continuous (density ε) := by unfold density; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := -1) (b := 1) (f := cdf ε) (f' := density ε) (g := g)
    (fun x _ => cdf_derivative ε x) hd.continuousOn hg
  rw [cdf_low,cdf_high he] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp [g,min_eq_right hu.2,max_eq_right hu.1]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    have hu : cdf ε x ∈ Icc (0:ℝ) 1 := by
      have hp := normalizer_pos he
      constructor
      · exact div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr
          (mul_nonneg (sq_nonneg _) (by linarith [hx.1])))) hp.le
      · rw [cdf,div_le_one hp,normalizer,sub_le_sub_iff_right,exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg ε)]
    simp [g,min_eq_right hu.2,max_eq_right hu.1,cdf_inverse he hx]

end Polygon.Hinge.Tent.FourBridge
