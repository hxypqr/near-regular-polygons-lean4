import Polygon.OrbitHexWavePatchTest
import Polygon.OrbitHexWavePatchGrowth

/-! A weighted Cauchy inequality for the two gradient terms in the
localized wave equation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real MeasureTheory Capacity.Dirichlet Tail.Physical
open scoped RealInnerProductSpace

lemma young {a b : ℝ} (ha : 0 < a) (h : 1 ≤ a*b) (x y : ℝ) :
    x*y ≤ a*x^2 + b*y^2 := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg y),sq_nonneg (a*x-y),
    sq_nonneg (a*x)]

lemma pointwise {a b L : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    {g : Plane} (hg : ‖g‖ ≤ L) (h : g ≠ 0 → 1 ≤ a*b)
    (x y : ℝ) (u v : Plane) :
    |⟪v,x • g⟫ - ⟪u,y • g⟫| ≤ L *
      (a * (x^2 + ‖u‖^2) + b * (y^2 + ‖v‖^2)) := by
  by_cases hz : g = 0
  · simp only [hz,smul_zero,inner_zero_right,sub_zero,abs_zero]
    positivity
  have h₁ := (abs_real_inner_le_norm v g).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm u g).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
  have h₃ := young ha (h hz) |x| ‖v‖
  have h₄ := young ha (h hz) ‖u‖ |y|
  rw [sq_abs] at h₃
  rw [sq_abs] at h₄
  refine (abs_sub _ _).trans ?_
  rw [real_inner_smul_right,real_inner_smul_right,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hL]

variable {χ f : Plane → ℝ} {K Q : Body}

def size (z : H Q) := ‖embed Q z‖^2 + ‖grad Q z‖^2

theorem cost (B : Multiplier χ) (A : Multiplier f) {a b L : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hf : ∀ p, 0 < 1+f p)
    (hg : ∀ p, ‖Polygon.Strict.grad χ p‖ ≤ L)
    (h : ∀ p, Polygon.Strict.grad χ p ≠ 0 → 1 ≤ a * (1+f p) * b)
    (u : H K) (z : H Q) :
    |defect B u z| ≤ L *
      (a * (mass A (embed K u) + potential A (grad K u)) + b * size z) := by
  let X := embed K u
  let Y := embed Q z
  let U := grad K u
  let V := grad Q z
  have hi := L2.integrable_inner (𝕜:=ℝ) V (B.deriv X)
  have hj := L2.integrable_inner (𝕜:=ℝ) U (B.deriv Y)
  have hX := L2.integrable_inner (𝕜:=ℝ) X (value A X)
  have hY := L2.integrable_inner (𝕜:=ℝ) Y Y
  have hU := L2.integrable_inner (𝕜:=ℝ) U (field A U)
  have hV := L2.integrable_inner (𝕜:=ℝ) V V
  have h₁ : Integrable (fun x => a *
      (⟪X x,value A X x⟫ + ⟪U x,field A U x⟫)) :=
    Integrable.const_mul (hX.add hU) a
  have h₂ : Integrable (fun x => b * (⟪Y x,Y x⟫ + ⟪V x,V x⟫)) :=
    Integrable.const_mul (hY.add hV) b
  change |⟪V,B.deriv X⟫ - ⟪U,B.deriv Y⟫| ≤ L *
    (a * (⟪X,value A X⟫ + ⟪U,field A U⟫) + b * (‖Y‖^2 + ‖V‖^2))
  rw [← real_inner_self_eq_norm_sq Y,← real_inner_self_eq_norm_sq V]
  simp only [L2.inner_def]
  rw [← integral_sub hi hj,← integral_add hX hU,← integral_add hY hV,
    ← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((h₁.add h₂).const_mul L) ?_
  filter_upwards [B.deriv_eq X,B.deriv_eq Y,value_ae A X,field_ae A U] with p hx hy hv hw
  simp only [hx,hy,hv,hw,real_inner_smul_right,real_inner_self_eq_norm_sq,Real.inner_apply,
    Real.norm_eq_abs,sq_abs]
  have hp := pointwise (mul_pos ha (hf p)) hb hL (hg p) (h p) (X p) (Y p) (U p) (V p)
  rw [real_inner_smul_right,real_inner_smul_right] at hp
  exact hp.trans (le_of_eq (by ring))

end Polygon.Hexagon.Packet.Energy.Patch
