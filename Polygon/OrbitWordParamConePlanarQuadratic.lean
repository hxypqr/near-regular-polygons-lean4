import Polygon.OrbitWordParamConePlanarSheets

/-! # A uniform bound for the incomplete quadratic oscillatory integral -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel

def quadratic (ξ t : ℝ) := phase (ξ*t^2)

lemma quadratic_cont (ξ : ℝ) : Continuous (quadratic ξ) := by
  unfold quadratic phase
  fun_prop

lemma quadratic_deriv (ξ t : ℝ) :
    HasDerivAt (quadratic ξ) ((t:ℂ) * (2*Complex.I*ξ) * quadratic ξ t) t := by
  have he := ((((hasDerivAt_id' t).pow 2).const_mul ξ).ofReal_comp.mul_const Complex.I).cexp
  convert he using 1 <;> first | rfl | (simp [quadratic,phase];ring)

lemma inverse_weight (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc a b, (t^2)⁻¹) = a⁻¹-b⁻¹ := by
  have hp (x) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hd (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun y : ℝ => -y⁻¹) ((x^2)⁻¹) x := by
    simpa [div_eq_mul_inv] using! ((hasDerivAt_id' x).inv (hp x hx).ne').neg
  have he : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc a b) :=
    (continuous_id.continuousOn.pow 2).inv₀ (fun _ hx => pow_ne_zero _ (hp _ hx).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd he.intervalIntegrable
  rw [intervalIntegral.integral_of_le hab] at h
  exact h.trans (by ring)

lemma quadratic_tail (ξ : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |ξ| * ‖∫ t in a..b, quadratic ξ t‖ ≤ a⁻¹ := by
  let g := fun t : ℝ => (↑(t⁻¹):ℂ)
  let k := fun t : ℝ => -(↑((t^2)⁻¹):ℂ)
  let c := 2*Complex.I*(ξ:ℂ)
  have hp (x) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hg (x) (hx : x ∈ uIcc a b) : HasDerivAt g (k x) x := by
    simpa [g,k,div_eq_mul_inv] using ((hasDerivAt_id' x).inv (hp x hx).ne').ofReal_comp
  have hk : ContinuousOn k (uIcc a b) := by
    have he : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc a b) :=
      (continuous_id.continuousOn.pow 2).inv₀ (fun _ hx => pow_ne_zero _ (hp _ hx).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn he).neg
  have hf : Continuous (fun t : ℝ => (t:ℂ) * c * quadratic ξ t) :=
    (Complex.continuous_ofReal.mul continuous_const).mul (quadratic_cont ξ)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=b) hg
    (fun t _ => quadratic_deriv ξ t) hk.intervalIntegrable (hf.intervalIntegrable _ _)
  have he : (∫ t in a..b, g t * ((t:ℂ) * c * quadratic ξ t)) =
      c * (∫ t in a..b, quadratic ξ t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have h₁ := (hp _ ht).ne'
    simp only [g,Complex.ofReal_inv]
    have h₂ : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
    field_simp
  have hb := ha.trans_le hab
  have hs : ‖∫ t in a..b, k t * quadratic ξ t‖ ≤ a⁻¹-b⁻¹ := by
    rw [← inverse_weight ha hab, intervalIntegral.integral_of_le hab]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with t
    simp only [norm_mul,k,norm_neg,Complex.norm_real,Real.norm_eq_abs,quadratic,
      norm_phase,mul_one,abs_of_nonneg (show 0 ≤ (t^2)⁻¹ by positivity)]
  have hv (t : ℝ) (ht : 0 < t) : ‖g t * quadratic ξ t‖ = t⁻¹ := by
    simp [g,quadratic,norm_phase,abs_of_pos ht]
  have hc : ‖c‖ = 2 * |ξ| := by simp [c]
  have hh : ‖c * (∫ t in a..b, quadratic ξ t)‖ ≤ (b⁻¹+a⁻¹) + (a⁻¹-b⁻¹) := by
    rw [← he]
    rw [hi]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hs)
    exact (norm_sub_le _ _).trans_eq (by rw [hv _ hb,hv _ ha])
  rw [norm_mul,hc] at hh
  linarith


def primitive (ξ x : ℝ) := ∫ t in (0:ℝ)..x, quadratic ξ t

lemma primitive_bound (ξ : ℝ) (hb : 0 ≤ b) : ‖primitive ξ b‖ ≤ b := by
  have h : ∀ t ∈ uIoc (0:ℝ) b, ‖quadratic ξ t‖ ≤ 1 :=
    fun _ _ => (norm_phase _).le
  simpa [primitive,abs_of_nonneg hb] using intervalIntegral.norm_integral_le_of_norm_le_const h

lemma primitive_scaled (ξ : ℝ) (hb : 0 ≤ b) :
    |ξ| * ‖primitive ξ b‖ ≤ 2*√|ξ| := by
  by_cases hn : ξ = 0
  · simp [hn]
  let r := (√|ξ|)⁻¹
  have hξ := abs_pos.mpr hn
  have hr : 0 < r := by unfold r; positivity
  have he : |ξ| * r = √|ξ| := by
    rw [show |ξ| * r = (√|ξ|)^2 * r by rw [sq_sqrt hξ.le]]
    unfold r
    field_simp
  have h₁ : |ξ| * ‖primitive ξ r‖ ≤ √|ξ| :=
    (mul_le_mul_of_nonneg_left (primitive_bound ξ hr.le) hξ.le).trans_eq he
  rcases le_total b r with h|h
  · refine (mul_le_mul_of_nonneg_left ((primitive_bound ξ hb).trans h) hξ.le).trans ?_
    rw [he]
    linarith [sqrt_nonneg |ξ|]
  have hi := (quadratic_cont ξ).intervalIntegrable (μ:=volume)
  have hs : primitive ξ b = primitive ξ r + ∫ t in r..b, quadratic ξ t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r b)).symm
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hξ.le).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add h₁ ((quadratic_tail ξ hr h).trans_eq (inv_inv _))

lemma primitive_deriv (ξ x : ℝ) : HasDerivAt (primitive ξ) (quadratic ξ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((quadratic_cont ξ).intervalIntegrable _ _)
    (quadratic_cont ξ).stronglyMeasurable.stronglyMeasurableAtFilter
    (quadratic_cont ξ).continuousAt

end Slab.Panel


end Polygon.Transfer.NormalForm.Cone
