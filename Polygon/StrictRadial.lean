import Polygon.StrictGreen

/-! Compactly supported radial barriers with positive Laplacian
away from an arbitrarily small concentric ball. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

private def g₁ (t : ℝ) := t⁻¹^2 * expNegInvGlue t
private def g₂ (t : ℝ) := (t⁻¹^2 * (t⁻¹^2 - 2*t⁻¹)) * expNegInvGlue t

private lemma dg₀ (t : ℝ) : HasDerivAt expNegInvGlue (g₁ t) t := by
  simpa [g₁] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

private lemma dg₁ (t : ℝ) : HasDerivAt g₁ (g₂ t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X * Polynomial.X) t
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,mul_one,Polynomial.eval_add] at h
  unfold g₁ g₂
  simpa only [pow_two,two_mul] using h

def arg (c : Plane) (R b : ℝ) (x : Plane) := b*(R^2 - ‖x-c‖^2)
def radial (c : Plane) (R b : ℝ) := expNegInvGlue ∘ arg c R b

private lemma arg_deriv (c : Plane) (R b : ℝ) (x : Plane) :
    HasFDerivAt (arg c R b) (b • (-(2 • innerSL ℝ (x-c)) : Plane →L[ℝ] ℝ)) x := by
  have hd := ((((hasFDerivAt_id (𝕜:=ℝ) x).sub_const c).norm_sq).const_sub (R^2)).const_mul b
  rw [ContinuousLinearMap.comp_id] at hd
  exact hd

private lemma D_radial (c : Plane) (R b : ℝ) (i : Fin 2) :
    D i (radial c R b) =
      fun x => g₁ (arg c R b x) * ((-2*b) * inner ℝ (axis i) (x-c)) := by
  funext x
  have hd := (dg₀ (arg c R b x)).comp_hasFDerivAt x (arg_deriv c R b x)
  rw [D,radial,hd.fderiv]
  simp only [smul_apply,neg_apply,add_apply,
    innerSL_apply_apply,smul_eq_mul,two_smul,real_inner_comm (axis i)]
  ring

private lemma D2_radial (c : Plane) (R b : ℝ) (i : Fin 2) (x : Plane) :
    D i (D i (radial c R b)) x =
      4*b^2*g₂ (arg c R b x) * ((x-c) i)^2 - 2*b*g₁ (arg c R b x) := by
  have h₁ := (dg₁ (arg c R b x)).comp_hasFDerivAt x (arg_deriv c R b x)
  have h₂ : HasFDerivAt (fun y => inner ℝ (axis i) (y-c)) (innerSL ℝ (axis i)) x := by
    have h := (innerSL ℝ (axis i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  rw [D_radial,D]
  change fderiv ℝ ((g₁ ∘ arg c R b) *
    (fun y => (-2*b) * inner ℝ (axis i) (y-c))) x (axis i) = _
  rw [(h₁.mul (h₂.const_mul (-2*b))).fderiv]
  simp [axis,
    EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left, two_smul]
  ring

lemma lap_radial (c : Plane) (R b : ℝ) (x : Plane) :
    lap (radial c R b) x =
    4*b * (b* ‖x-c‖^2*g₂ (arg c R b x) - g₁ (arg c R b x)) := by
  rw [lap,Pi.add_apply,D2_radial,D2_radial,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  ring

lemma radial_support (c : Plane) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    tsupport (radial c R b) ⊆ closedBall c R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra! h
  apply hx
  apply expNegInvGlue.zero_of_nonpos
  exact mul_nonpos_of_nonneg_of_nonpos hb.le (by nlinarith)

lemma radial_smooth (c : Plane) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    Trials.Smooth (radial c R b) := by
  have h : ContDiff ℝ ∞ (arg c R b) := by
    have h' : ContDiff ℝ ∞ (fun x : Plane => ‖x-c‖^2) := (contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)
    exact contDiff_const.mul (contDiff_const.sub h')
  exact ⟨expNegInvGlue.contDiff.comp h,
    (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _) (radial_support c hR hb)⟩

private lemma lap_pos_aux {b s t : ℝ} (ht : 0 < t) (h : t^2 < b*s*(1-2*t)) :
    0 < b*s*g₂ t - g₁ t := by
  have he : b*s*g₂ t - g₁ t =
      ((b*s*(1-2*t) - t^2) * expNegInvGlue t) / t^4 := by
    unfold g₁ g₂
    field_simp
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr h) (expNegInvGlue.pos_of_pos ht)) (by positivity)

lemma barrier (c : Plane) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ (v : Plane → ℝ), Trials.Smooth v ∧ tsupport v ⊆ closedBall c R ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x ∉ ball c R, lap v x = 0) ∧
      ∀ x ∈ ball c R, x ∉ ball c r → 0 < lap v x := by
  let b := r^2 / (R^4 + 2*R^2*r^2 + 1)
  have hb : 0 < b := by unfold b; positivity
  have hsmall : b*(R^4 + 2*R^2*r^2) < r^2 := by
    unfold b
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [sq_pos_of_pos hr]
  refine ⟨radial c R b,radial_smooth c hR hb,radial_support c hR hb,
    fun _ => expNegInvGlue.nonneg _,?_,?_⟩
  · intro x hx
    rw [mem_ball,dist_eq_norm,not_lt] at hx
    have ht : arg c R b x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by nlinarith)
    rw [lap_radial]
    simp [g₂,g₁,expNegInvGlue.zero_of_nonpos ht]
  · intro x hx hx'
    rw [mem_ball,dist_eq_norm] at hx hx'
    rw [lap_radial]
    apply mul_pos (by positivity)
    apply lap_pos_aux
    · exact mul_pos hb (by nlinarith [norm_nonneg (x-c)])
    let t := arg c R b x
    have ht : 0 < t := mul_pos hb (by nlinarith [norm_nonneg (x-c)])
    have hle : t ≤ b * R^2 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hb.le
    have hh : b*R^4 < r^2*(1-2*t) := by
      linarith only [hsmall,mul_le_mul_of_nonneg_right hle (sq_nonneg r)]
    have hpos : 0 < 1-2*t := pos_of_mul_pos_right ((by positivity : 0 < b*R^4).trans hh)
      (sq_nonneg r)
    have hh' := hh.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le (not_lt.mp hx') 2) hpos.le)
    calc
      t^2 ≤ (b*R^2)^2 := pow_le_pow_left₀ ht.le hle 2
      _ = b * (b*R^4) := by ring
      _ < b * (‖x-c‖^2*(1-2*t)) := mul_lt_mul_of_pos_left hh' hb
      _ = _ := (mul_assoc _ _ _).symm

end Polygon.Strict
