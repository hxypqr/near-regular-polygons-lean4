import Polygon.TailPole

/-! Constancy of the jump of the two simple-pole integrals.
Differentiation in heat time removes the denominator on each ray. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

variable {v : ℂ} {a t : ℝ}

theorem moment_zero (hv : OnRay v) (a : ℝ) (ht : 0 < t) :
    moment v a 0 t = Complex.exp (t * (a:ℂ)) / (t:ℂ) := by
  have hv0 : v ≠ 0 := fun he => by simpa only [he,Complex.zero_re,zero_ne_one] using hv.1
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hneg : (-(t:ℂ)*v).re < 0 := by
    rw [neg_mul,Complex.neg_re,Complex.re_ofReal_mul,hv.1,mul_one]
    exact neg_lt_zero.mpr ht
  have h (s : ℝ) : pole v a 0 t s =
      v * Complex.exp (t * (a:ℂ)) * Complex.exp ((-(t:ℂ)*v)*s) := by
    rw [pole,phase,shift,pow_zero,div_one,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  rw [moment,funext h,integral_const_mul,integral_exp_mul_complex_Ioi hneg]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  field_simp

lemma pole_dt (hv : OnRay v) (ha : a ≠ 0) (t s : ℝ) :
    HasDerivAt (fun r => pole v a 1 r s) (pole v a 0 t s) t := by
  have he := (((hasDerivAt_id' t).ofReal_comp.mul_const (shift v a s)).cexp.const_mul v).div_const
    (shift v a s ^ 1)
  have hn := shift_ne hv ha s
  rw [show pole v a 0 t s = v * (phase v a t s * ((↑(1:ℝ):ℂ) * shift v a s)) /
      (shift v a s ^ 1) by rw [pole,pow_zero,div_one,Complex.ofReal_one,one_mul,pow_one];field_simp]
  exact he

lemma pole_dom (hv : OnRay v) (a : ℝ) (ht : 0 < t) {s x : ℝ}
    (hs : s ∈ Ioi (0:ℝ)) (hx : x ∈ Ioo (t/2) (2*t)) :
    ‖pole v a 0 x s‖ ≤ ‖v‖ * exp (2*t*|a|) * exp (-(t/2)*s) := by
  rw [pole,pow_zero,div_one,norm_mul,phase_norm hv,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self a) (by linarith [hx.1] : 0 ≤ x)
  have h2 := mul_le_mul_of_nonneg_right hx.2.le (abs_nonneg a)
  have h3 := mul_le_mul_of_nonneg_right hx.1.le (le_of_lt (mem_Ioi.mp hs))
  linarith only [h1,h2,h3]

theorem moment_dt (hv : OnRay v) (ha : a ≠ 0) (ht : 0 < t) :
    HasDerivAt (moment v a 1) (Complex.exp (t * (a:ℂ)) / (t:ℂ)) t := by
  rw [← moment_zero hv a ht]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := pole v a 1)
    (F' := pole v a 0) (μ := volume.restrict (Ioi (0:ℝ)))
    (Ioo_mem_nhds (half_lt_self ht) (by linarith : t < 2*t))
    (Eventually.of_forall fun x => (cont_pole hv ha 1 x).aestronglyMeasurable)
    (pole_int hv ha 1 ht) (cont_pole hv ha 0 t).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs _ hx => pole_dom hv a ht hs hx)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos ht)) 0).integrable.const_mul _)
    (ae_of_all _ fun s x _ => pole_dt hv ha x s)).2

theorem jump_const (ha : a ≠ 0) (ht : 0 < t) {r : ℝ} (hr : 0 < r) :
    jump a 1 t = jump a 1 r := by
  have h (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : HasDerivAt (jump a 1) 0 x := by
    have hd := (moment_dt lo_on ha (mem_Ioi.mp hx)).sub (moment_dt hi_on ha (mem_Ioi.mp hx))
    rw [sub_self] at hd
    exact hd
  refine (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) ?_ ht hr
  intro x hx
  rw [fderivWithin_of_isOpen isOpen_Ioi hx,(h x hx).hasFDerivAt.fderiv]
  simp

end Polygon.Tail
