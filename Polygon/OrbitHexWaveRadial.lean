import Polygon.OrbitHexWaveFourier

/-! A pair of radial integrations by parts, uniform in the frequency.
The estimate includes frequency zero. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Filter Topology MeasureTheory

def pulse (a : ℝ → ℂ) (q : ℝ) :=
  ∫ t in (0:ℝ)..1, a t * phase (q*t)

variable {a : ℝ → ℂ} {B : ℝ}

lemma pulse_bound (q : ℝ) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖a t‖ ≤ B) :
    ‖pulse a q‖ ≤ B := by
  have hi : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖a t * phase (q*t)‖ ≤ B := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht
    rw [norm_mul,norm_phase,mul_one]
    exact hb t ⟨ht.1.le,ht.2⟩
  simpa [pulse] using intervalIntegral.norm_integral_le_of_norm_le_const hi

lemma pulse_step (ha : Amplitude a) (q : ℝ) :
    ‖pulse (deriv a) q‖ = |q| * ‖pulse a q‖ := by
  let b (t : ℝ) := a t * phase (q*t)
  let c (t : ℝ) := deriv a t * phase (q*t)
  let z := (q:ℂ) * Complex.I
  have hp : Continuous (fun t => phase (q*t)) := by unfold phase; fun_prop
  have hb : Continuous b := ha.smooth.continuous.mul hp
  have hc : Continuous c := ha.derivative.smooth.continuous.mul hp
  have hd (t : ℝ) : HasDerivAt b (c t + z * b t) t := by
    have hf := (ha.smooth.differentiable (by simp) t).hasDerivAt
    have he := (((hasDerivAt_id' t).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert hf.mul he using 1 <;> first | rfl | (simp [b,c,z,phase]; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=b) (f':=fun t => c t + z*b t) (fun t _ => hd t)
    ((hc.add (continuous_const.mul hb)).intervalIntegrable (0:ℝ) 1)
  have h₁ : b 1 = 0 := by simp [b,ha.high.self_of_nhds]
  have h₀ : b 0 = 0 := by simp [b,ha.low.self_of_nhds]
  have hz : Continuous (fun t => z * b t) := continuous_const.mul hb
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hz.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,h₁,h₀,sub_zero] at hi
  have hl : pulse (deriv a) q = -(z * pulse a q) := eq_neg_of_add_eq_zero_left hi
  rw [hl,norm_neg,norm_mul,show ‖z‖ = |q| by simp [z]]

lemma pulse_decay (ha : Amplitude a) (q : ℝ)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖a t‖ ≤ B/2)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖deriv (deriv a) t‖ ≤ B/2) :
    ‖pulse a q‖ ≤ B * (1 + q^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1 + q^2)]
  have he := pulse_bound q hc
  rw [pulse_step ha.derivative,pulse_step ha,← mul_assoc,← sq,sq_abs] at he
  linarith [pulse_bound q hb]

end Polygon.Hexagon.Packet.Strict
