import Polygon.CornerRateKernelSplitBridge

/-! Deterministic scale factors for rescaling the two parts to unit time. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def cut {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Cut where
  a := s/(s+t)
  b := t/(s+t)
  ha := by positivity
  hb := by positivity
  total := by rw [← add_div, div_self (by positivity)]

lemma coeff_first {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    √(2*s) = √(2*(s+t)) * √(cut hs ht).a := by
  rw [← sqrt_mul (by positivity), show (cut hs ht).a = s/(s+t) from rfl]
  congr 1
  field_simp

lemma coeff_second {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    √(2*t) = √(2*(s+t)) * √(cut hs ht).b := by
  rw [← sqrt_mul (by positivity), show (cut hs ht).b = t/(s+t) from rfl]
  congr 1
  field_simp

lemma coeff_mid {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    √(2*s*t/(s+t)) = √(2*(s+t)) * (√(cut hs ht).a * √(cut hs ht).b) := by
  rw [← mul_assoc, ← coeff_first hs ht, ← sqrt_mul (by positivity),
    show (cut hs ht).b = t/(s+t) from rfl]
  congr 1
  ring

lemma Cut.mixed (c : Cut) (u v : Plane) :
    (√c.a * √c.b) • c.mix ((√c.a)⁻¹ • u, (√c.b)⁻¹ • (v-u)) = u - c.a • v := by
  have ha : 0 < √c.a := sqrt_pos.2 c.ha
  have hb : 0 < √c.b := sqrt_pos.2 c.hb
  have h₁ : √c.a * √c.b * (√c.b * (√c.a)⁻¹) = c.b := by
    rw [show √c.a * √c.b * (√c.b * (√c.a)⁻¹) = √c.b ^ 2 by field_simp, sq_sqrt c.hb.le]
  have h₂ : √c.a * √c.b * (√c.a * (√c.b)⁻¹) = c.a := by
    rw [show √c.a * √c.b * (√c.a * (√c.b)⁻¹) = √c.a ^ 2 by field_simp, sq_sqrt c.ha.le]
  change (√c.a * √c.b) • (√c.b • (√c.a)⁻¹ • u - √c.a • (√c.b)⁻¹ • (v-u)) = _
  rw [smul_sub, smul_smul √c.b, smul_smul √c.a, smul_smul, smul_smul, h₁, h₂]
  rw [show c.b = 1 - c.a by linarith [c.total]]
  module

end Polygon.CornerRate.Kernel.Split

