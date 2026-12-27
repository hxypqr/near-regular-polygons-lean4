import Polygon.OrbitSectorClockLaw
import Polygon.BridgeOriented

/-! # Two different positive endpoints of a scalar bridge -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

def positive (a b : ℝ) : Set RPath :=
  {γ | ∀ t : Time, 0 < (1-t.val)*a + t.val*b - scalarLoop γ t}

lemma positive_open (a b : ℝ) : IsOpen (positive a b) := by
  let g : Curve := ⟨fun t => (1-t.val)*a + t.val*b,by fun_prop⟩
  have he : positive a b = {γ | peak (scalarLoop γ - g) < 0} := by
    ext γ
    simp only [positive,mem_setOf_eq,strict_peak]
    apply forall_congr'
    intro t
    change 0 < (1-t.val)*a + t.val*b - scalarLoop γ t ↔
      scalarLoop γ t - ((1-t.val)*a + t.val*b) < 0
    rw [sub_pos,sub_neg]
  rw [he]
  exact isOpen_lt (continuous_peak.comp (scalarLoop.continuous.sub continuous_const)) continuous_const

lemma Clock.positive_preimage (c : Clock) :
    c.move ⁻¹' positive c.a c.b = {γ | peak (scalarLoop γ) < sqrt (c.a*c.b)} := by
  ext γ
  simp only [mem_preimage,positive,mem_setOf_eq,strict_peak]
  have he (t : Time) : 0 < (1-t.val)*c.a + t.val*c.b - scalarLoop (c.move γ) t ↔
      scalarLoop γ (c.σ t) < sqrt (c.a*c.b) := by
    rw [c.pin_move,sub_pos]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ (c.s_pos t)]
    have hz : c.scale t * sqrt (c.a*c.b) = c.d t :=
      div_mul_cancel₀ _ (sqrt_pos_of_pos (mul_pos c.ha c.hb)).ne'
    rw [hz]
    rfl
  simp_rw [he]
  constructor
  · intro h s
    obtain ⟨t,rfl⟩ := c.onto s
    exact h t
  exact fun h t => h _

theorem positive_bridge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    standardReal.real {γ | ∀ t : Time, 0 < (1-t.val)*a + t.val*b - scalarLoop γ t} =
      1 - exp (-2*a*b) := by
  let c : Clock := ⟨a,b,ha,hb⟩
  have hs := sqrt_pos_of_pos (mul_pos ha hb)
  have hm : MeasurableSet {γ | sqrt (a*b) ≤ peak (scalarLoop γ)} :=
    measurableSet_le measurable_const (continuous_peak.comp scalarLoop.continuous).measurable
  change standardReal.real (positive c.a c.b) = _
  rw [← c.preserving.measureReal_preimage (positive_open _ _).measurableSet.nullMeasurableSet,
    c.positive_preimage]
  have he : {γ | peak (scalarLoop γ) < sqrt (c.a*c.b)} =
      {γ | sqrt (a*b) ≤ peak (scalarLoop γ)}ᶜ := by
    ext γ
    simp [c]
  rw [he,probReal_compl_eq_one_sub hm,scalar_ge _ hs,sq_sqrt (mul_pos ha hb).le,mul_assoc]

theorem positive_scaled {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    standardReal.real {γ | ∀ t : Time, 0 < (1-t.val)*a + t.val*b - sqrt h * scalarLoop γ t} =
      1 - exp (-2*a*b/h) := by
  have hp := sqrt_pos_of_pos hh
  have he : {γ | ∀ t : Time, 0 < (1-t.val)*a + t.val*b - sqrt h * scalarLoop γ t} =
      positive (a/sqrt h) (b/sqrt h) := by
    ext γ
    simp only [positive,mem_setOf_eq]
    apply forall_congr'
    intro t
    rw [sub_pos,sub_pos,← mul_div_assoc,← mul_div_assoc,← add_div,lt_div_iff₀ hp,mul_comm (scalarLoop _ _)]
  rw [he]
  have ht := positive_bridge (div_pos ha hp) (div_pos hb hp)
  change standardReal.real (positive _ _) = _ at ht
  rw [ht,show -2*(a/sqrt h)*(b/sqrt h) = -2*a*b/h by
    rw [mul_assoc,div_mul_div_comm,← sq,sq_sqrt hh.le];ring]

theorem positive_scaled_add {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    standardReal.real {γ | ∀ t : Time, 0 < (1-t.val)*a + t.val*b + sqrt h * scalarLoop γ t} =
      1 - exp (-2*a*b/h) := by
  let D := {γ : RPath | ∀ t : Time, 0 < (1-t.val)*a + t.val*b - sqrt h * scalarLoop γ t}
  have hm : MeasurableSet D := by
    let g : Curve := ⟨fun t => (1-t.val)*a + t.val*b,by fun_prop⟩
    have he : D = {γ | peak (sqrt h • scalarLoop γ - g) < 0} := by
      ext γ
      simp only [D,mem_setOf_eq,strict_peak]
      apply forall_congr'
      intro t
      change 0 < _ - _ ↔ sqrt h * scalarLoop γ t - ((1-t.val)*a + t.val*b) < 0
      rw [sub_pos,sub_neg]
    rw [he]
    exact (isOpen_lt (continuous_peak.comp
      ((scalarLoop.continuous.const_smul (sqrt h)).sub continuous_const)) continuous_const).measurableSet
  rw [← positive_scaled ha hb hh,← neg_preserving.measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext γ
  simp only [mem_setOf_eq,mem_preimage,D,map_neg,ContinuousMap.neg_apply,mul_neg,sub_neg_eq_add]

end Hinge.Tent.FourBridge
end Polygon
