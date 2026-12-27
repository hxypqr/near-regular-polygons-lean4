import Polygon.OrbitHexWaveConeMoments

/-! Differentiation in semiclassical frequency gives time moments.
The powers of h lost by differentiation are recovered by oscillation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Set
open scoped ContDiff

variable {A : ℝ → ℂ} {d : ℝ}

def bandTail (A : ℝ → ℂ) (d h q : ℝ) := tail A d (q/h)

lemma bandTail_deriv (ha : ContinuousOn A (uIcc 0 d)) (h q : ℝ) :
    HasDerivAt (bandTail A d h)
      ((Complex.I/(h:ℂ)) * bandTail (moment 1 A) d h q) q := by
  let w (u t : ℝ) := phase (u/h*t)
  let F (u t : ℝ) := A t * w u t
  let G (u t : ℝ) := (Complex.I/(h:ℂ)) * (moment 1 A t * w u t)
  let b (t : ℝ) := ‖Complex.I/(h:ℂ)‖ * ‖moment 1 A t‖
  have hw (u : ℝ) : Continuous (w u) := by unfold w phase;fun_prop
  have hc : ContinuousOn (moment 1 A) (uIcc 0 d) :=
    (Complex.continuous_ofReal.pow 1).continuousOn.mul ha
  have hF (u : ℝ) : IntervalIntegrable (F u) volume 0 d :=
    (ha.mul (hw u).continuousOn).intervalIntegrable
  have hG : IntervalIntegrable (G q) volume 0 d :=
    (continuousOn_const.mul (hc.mul (hw q).continuousOn)).intervalIntegrable
  have hb : IntervalIntegrable b volume 0 d :=
    (continuousOn_const.mul hc.norm).intervalIntegrable
  have hd (t u : ℝ) : HasDerivAt (fun x => F x t) (G u t) u := by
    have he := ((((hasDerivAt_id' u).div_const h).mul_const t).ofReal_comp.mul_const
      Complex.I).cexp
    convert he.const_mul (A t) using 1 <;> first | rfl | (simp [G,w,phase,moment];ring)
  have hs := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (x₀:=q) (s:=univ) (by simp)
    (Eventually.of_forall fun u => (hF u).def'.aestronglyMeasurable) (hF q)
    hG.def'.aestronglyMeasurable (Eventually.of_forall fun t _ u _ => by
      simp [G,w,b,norm_phase]) hb
    (Eventually.of_forall fun t _ u _ => hd t u)
  unfold G at hs
  rw [intervalIntegral.integral_const_mul] at hs
  exact hs.2

lemma bandTail_iterated (ha : ContinuousOn A (uIcc 0 d)) (h : ℝ) (k : ℕ) :
    iteratedDeriv k (bandTail A d h) =
      fun q => (Complex.I/(h:ℂ))^k * bandTail (moment k A) d h q := by
  induction k with
  | zero =>
    have he : moment 0 A = A := by ext t; simp [moment]
    simp [he]
  | succ k ih =>
    have hc : ContinuousOn (moment k A) (uIcc 0 d) :=
      (Complex.continuous_ofReal.pow k).continuousOn.mul ha
    have he : moment 1 (moment k A) = moment (k+1) A := by
      ext t
      simp [moment,pow_succ',mul_assoc]
    ext1 q
    rw [iteratedDeriv_succ,ih]
    rw [((bandTail_deriv hc h q).const_mul ((Complex.I/(h:ℂ))^k)).deriv,he,pow_succ,mul_assoc]

theorem bandTail_estimate (hd : 0 < d) (ha : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ A t)
    (hz : A =ᶠ[𝓝 d] (0:ℝ → ℂ)) (k : ℕ) :
    ∃ B : ℝ, ∀ h q : ℝ, 0 < h →
      |q|^(k+1) * ‖iteratedDeriv k (bandTail A d h) q‖ ≤ B * h := by
  have hc : ContinuousOn A (uIcc 0 d) := by
    rw [uIcc_of_le hd.le]
    exact fun t ht => (ha t ht).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := moment_bound hd ha hz k
  refine ⟨B,fun h q hh => ?_⟩
  rw [bandTail_iterated hc,norm_mul,norm_pow,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  have hi := mul_le_mul_of_nonneg_right (hB (q/h)) hh.le
  rw [abs_div,abs_of_pos hh] at hi
  refine le_trans (le_of_eq ?_) hi
  unfold bandTail
  rw [div_pow,div_pow,pow_succ h]
  field_simp
  simp only [one_pow,mul_one]

end Polygon.Hexagon.Packet.Front
