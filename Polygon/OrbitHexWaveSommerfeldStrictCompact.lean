import Polygon.OrbitHexWaveSommerfeldStrictWeight

/-! Compactify the half line by s = 1/(1+t). The translated angle kernel,
after removal of a fixed decaying exponential, extends smoothly to s = 0. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff


open Polygon.CornerRate.Angle.Sommerfeld
namespace Fold
variable {u : Angle} {a b t s : ℝ}

def decay (b s : ℝ) := exp b * expNegInvGlue (s/b)

lemma decay_eq (hb : 0 < b) (ht : 0 ≤ t) :
    decay b (1/(1+t)) = exp (-b*t) := by
  have h : 0 < (1/(1+t))/b := by positivity
  rw [decay,expNegInvGlue,if_neg h.not_ge,←exp_add]
  congr 1
  field_simp
  ring

lemma decay_nonneg (b s : ℝ) : 0 ≤ decay b s :=
  mul_nonneg (exp_pos _).le (expNegInvGlue.nonneg _)

def q (a s : ℝ) (z : Angle × ℝ) :=
  exp (-(π/z.1.1)*z.2) * decay (π/z.1.1-a) s

lemma q_nonneg (a s : ℝ) (z : Angle × ℝ) : 0 ≤ q a s z :=
  mul_nonneg (exp_pos _).le (decay_nonneg ..)

lemma q_eq (z : Angle × ℝ) (ha : a < π/z.1.1) (ht : 0 ≤ t) :
    exp (-a*t) * q a (1/(1+t)) z = exp (-(π/z.1.1*(z.2+t))) := by
  rw [q,decay_eq (sub_pos.mpr ha) ht,←exp_add,←exp_add]
  congr 1
  ring

def divisor (r x : ℝ) := 1+r^2-2*r*cos x

lemma divisor_pos {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < 1-cos x) :
    0 < divisor r x := by
  rcases hr.eq_or_lt with h | h
  · simp [divisor,←h]
  unfold divisor
  nlinarith [sq_nonneg (r-1), mul_pos h hx]

lemma sine_eq (d x : ℝ) :
    sine d x = exp (-d) * sin x / divisor (exp (-d)) x := by
  have he : divisor (exp (-d)) x = exp (-d) * (2*(cosh d-cos x)) := by
    rw [divisor,Real.cosh_eq,exp_neg]
    field_simp
  rw [sine,he,mul_div_mul_left _ _ (exp_pos _).ne']

def pulse (a s : ℝ) (z : Angle × ℝ) :=
  (-2/z.1.1) * ((q a s z * sin (A z.1+B z.1)/divisor (q 0 s z) (A z.1+B z.1) +
    q a s z * sin (A z.1-B z.1)/divisor (q 0 s z) (A z.1-B z.1))/2)

lemma pulse_eq (z : Angle × ℝ) (ha : a < π/z.1.1) (hb : 0 < π/z.1.1) (ht : 0 ≤ t) :
    density (z+(0,t)) = exp (-a*t) * pulse a (1/(1+t)) z := by
  have h₀ := q_eq z hb ht
  rw [neg_zero,zero_mul,exp_zero,one_mul] at h₀
  rw [density_eq,angular,sine_eq,sine_eq,pulse]
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
  rw [h₀,←q_eq z ha ht]
  ring

lemma q_smooth (ha : a < π/u.1) (hu : 0 < u.1) (s p : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (q a)) (s,u,p) := by
  have h : ContDiffAt ℝ ∞ (fun z : ℝ × Angle × ℝ => π/z.2.1.1) (s,u,p) :=
    contDiffAt_const.div (by fun_prop) hu.ne'
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × Angle × ℝ => z.1/(π/z.2.1.1-a)) (s,u,p) :=
    contDiffAt_fst.div (h.sub contDiffAt_const) (sub_pos.mpr ha).ne'
  exact (h.neg.mul (contDiffAt_snd.snd)).exp.mul
    ((h.sub contDiffAt_const).exp.mul (expNegInvGlue.contDiff.contDiffAt.comp _ hd))

lemma pulse_smooth (h : Legal u) (ha : a < π/u.1) (s p : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (pulse a)) (s,u,p) := by
  have hu := h.positive
  have h₁ := q_smooth ha hu s p
  have h₂ := q_smooth (a:=0) (by positivity : 0 < π/u.1) hu s p
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × Angle × ℝ => A z.2.1) (s,u,p) :=
    contDiffAt_const.div (by fun_prop) hu.ne'
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × Angle × ℝ => B z.2.1) (s,u,p) :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hu.ne'
  have hf : ContDiffAt ℝ ∞ (fun z : ℝ × Angle × ℝ => -2/z.2.1.1) (s,u,p) :=
    contDiffAt_const.div (by fun_prop) hu.ne'
  have he {x : ℝ × Angle × ℝ → ℝ} (hx : ContDiffAt ℝ ∞ x (s,u,p))
      (hy : 0 < 1-cos (x (s,u,p))) :
      ContDiffAt ℝ ∞ (fun z => q a z.1 z.2 * sin (x z) / divisor (q 0 z.1 z.2) (x z)) (s,u,p) :=
    (h₁.mul hx.sin).div ((contDiffAt_const.add (h₂.pow 2)).sub
      ((contDiffAt_const.mul h₂).mul hx.cos)) (divisor_pos (q_nonneg ..) hy).ne'
  exact hf.mul (((he (hc.add hd) h.denominators.1).add
    (he (hc.sub hd) h.denominators.2)).div_const 2)

end Fold
end Polygon.Transfer.NormalForm.Cone

