import Polygon.OrbitBandForm

/-! # The reciprocal of the inner twist as a continuation parameter -/
noncomputable section
namespace Polygon.Transfer
open Real OrbitMark OrbitMark.Closing Module Set
variable {u : ℝ}

lemma ClearAt.plane {d : ℕ} {g : ℝ × ℝ → ℝ} (h : Grid.Degree d g)
    {a b : ℝ → ℝ} (ha : ClearAt u (fun t (_ : Unit) => a t))
    (hb : ClearAt u (fun t (_ : Unit) => b t)) :
    ClearAt u (fun t (_ : Unit) => g (a t,b t)) := by
  induction h with
  | const _ c => exact const _
  | add _ _ i j => exact i.add j
  | scale c _ i => exact (const (fun _ => c)).mul i
  | mul L _ i =>
    have he (t) : L (a t,b t) = a t * L (1,0) + b t * L (0,1) := by
      have h' : (a t,b t) = a t • ((1,0) : ℝ × ℝ) + b t • ((0,1) : ℝ × ℝ) := by
        ext <;> simp
      rw [h',map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp only [he]
    exact ((ha.mul (const _)).add (hb.mul (const _))).mul i

namespace Shear.Label
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} (D : Label n A)

def outerAt (n : ℕ) (t y : ℝ) :=
  (-cot t - (y + (sy n 1 - 1)) / sx n 1) / Closing.scale n

def vary (t y : ℝ) : Dual ℝ ↥(space n) :=
  if D.chord then D.form t
  else (-sin t*y/sx n 1) • D.numerator (outerAt n t y,y⁻¹)

def special (n : ℕ) (t : ℝ) := -cot t * sx n 1 - (sy n 1 - 1)

omit [NeZero n] in
theorem outer_zero (h₅ : 5 ≤ n) (t : ℝ) : outerAt n t (special n t) = 0 := by
  unfold outerAt special
  rw [sub_add_cancel,mul_div_cancel_right₀ _ (sx_pos h₅ (by decide)).ne',sub_self,zero_div]

theorem vary_at (t : ℝ) (hb : 0 < D.b) :
    D.vary t (D.b:ℝ)⁻¹ = D.form t := by
  unfold vary
  split
  · rfl
  next hc =>
    have h : (D.b:ℝ) ≠ 0 := by positivity
    have he : sx n D.b = sx n 1 * D.b := by simp [sx,turns]; ring
    have hf : sy n D.b = 1 + (sy n 1-1)*D.b := by simp [sy,turns]; ring
    have hg : Y n D.chord D.b / X n D.chord D.b =
        ((D.b:ℝ)⁻¹+(sy n 1-1))/sx n 1 := by
      simp only [X,Y,if_neg hc,he,hf,div_eq_mul_inv,mul_inv_rev]
      field_simp
    rw [form,exponent,hg]
    simp only [outerAt,inv_inv,X,if_neg hc,he,div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem clear_vary (t : ℝ) (hu : u ≠ 0) :
    ClearAt u (fun y x => D.vary t y x) := by
  apply ClearAt.dual
  intro x
  by_cases h : D.chord = true
  · simp only [vary,if_pos h]
    exact ClearAt.const _
  have hi : ClearAt u (fun y (_ : Unit) => y) := ClearAt.analytic fun _ => analyticOnNhd_id
  have he : ClearAt u (fun y (_ : Unit) => outerAt n t y) := by
    simp only [outerAt,div_eq_mul_inv]
    exact ((ClearAt.const _).sub ((hi.add (.const _)).mul (.const _))).mul (.const _)
  obtain ⟨d,hd⟩ := D.polynomial x
  have hr : ClearAt u (fun y (_ : Unit) => y⁻¹) := ClearAt.inv analyticOnNhd_id hu
  simp only [vary,if_neg h,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv]
  exact (((ClearAt.const _).mul hi).mul (.const _)).mul (ClearAt.plane hd he hr)

end Shear.Label
end Polygon.Transfer
