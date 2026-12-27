import Polygon.OrbitWordParamConeEulerSymbol
import Polygon.OrbitWordParamConePlanarSingle

/-! # Uniform semiclassical bounds on arbitrary fixed frequency bands -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable (W : Slab) {D ξ : ℝ}

def semiAmplitude (h D p : ℝ) := (√h:ℂ) * W.planeAmplitude D (p/h)

lemma semi_phase (hh : 0 < h) (D p t : ℝ) :
    W.planar D h p t = (√h:ℂ)⁻¹ * phase (p/h*(D-t)) * W.semiAmplitude h D p := by
  rw [W.planar_phase,semiAmplitude]
  have hp : (√h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hh).ne'
  field_simp

lemma distance_joint (j : ℕ) {z : ℝ × ℝ} (hD : 0 < z.2) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun ξ => iteratedDeriv j (fun d => W.planeAmplitude d ξ))) z := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (W.planeAmplitude_smooth (z:=(z.2,z.1)) hD).comp
      (f:=fun q : ℝ × ℝ => (q.2,q.1)) z (by fun_prop)
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact partial_smooth ih

lemma semi_deriv (h p : ℝ) (hD : 0 < D) (j k : ℕ) :
    iteratedDeriv k (fun q => iteratedDeriv j (fun d => W.semiAmplitude h d q) D) p =
      (√h:ℂ) * ((h⁻¹)^k •
        iteratedDeriv k (fun q => iteratedDeriv j (fun d => W.planeAmplitude d q) D) (p/h)) := by
  let f := fun q => iteratedDeriv j (fun d => W.planeAmplitude d q) D
  have hc : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro q
    exact (W.distance_joint j (z:=(q,D)) hD).comp q (f:=fun q => (q,D)) (by fun_prop)
  have he : (fun q => iteratedDeriv j (fun d => W.semiAmplitude h d q) D) =
      fun q => (√h:ℂ) * f (h⁻¹*q) := by
    funext q
    unfold semiAmplitude f
    rw [iteratedDeriv_const_mul_field,div_eq_inv_mul]
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_smul
    (hc.of_le (WithTop.coe_le_coe.mpr le_top)),div_eq_inv_mul]

lemma semi_smooth (h : ℝ) {z : ℝ × ℝ} (hD : 0 < z.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.semiAmplitude h)) z :=
  contDiffAt_const.mul ((W.planeAmplitude_smooth (z:=(z.1,z.2/h)) hD).comp z
    (f:=fun q : ℝ × ℝ => (q.1,q.2/h)) (by fun_prop))

theorem semi_symbol (ha : 0 < a) (L : ℝ) (hb : 0 < b) (P : ℝ) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ D ∈ Icc a L, ∀ p : ℝ,
      b ≤ |p| → |p| ≤ P →
        ‖iteratedDeriv k (fun q => iteratedDeriv j (fun d => W.semiAmplitude h d q) D) p‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := W.plane_symbol ha L j k
  refine ⟨C*(1+√P)/b^k,by positivity,fun h hh D hd p hp hP => ?_⟩
  have hh₀ := hh.1
  have hp₀ := hb.trans_le hp
  have hv := div_ne_zero (abs_pos.mp hp₀) hh₀.ne'
  have h₁ := mul_le_mul_of_nonneg_left (hc D hd _ hv) (sqrt_nonneg h)
  have h₂ : √h*(C*(1+√|p/h|)) ≤ C*(1+√P) := by
    rw [mul_left_comm, mul_add,mul_one,abs_div,abs_of_pos hh₀,← Real.sqrt_mul hh₀.le,
      mul_div_cancel₀ _ hh₀.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add ((sqrt_le_sqrt hh.2).trans_eq sqrt_one)
      (sqrt_le_sqrt hP)) hC
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hp k) (norm_nonneg _)).trans ?_
  rw [semi_deriv W h p (ha.trans_le hd.1),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),norm_smul,Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hh₀]
  have h₃ := h₁.trans h₂
  rw [abs_div,abs_of_pos hh₀,div_eq_mul_inv,mul_pow] at h₃
  refine (le_of_eq ?_).trans h₃
  ring

end Slab


end Polygon.Transfer.NormalForm.Cone
