import Polygon.OrbitHexWaveFourier

/-! Nonstationary phase in a single nonlinear coordinate.
The reciprocal derivative and the amplitude can both depend on h.
All estimates involve only jets on the unit interval. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Filter Topology MeasureTheory Finset
open scoped ContDiff

variable {a r : ℝ → ℂ} {p : ℝ → ℝ} {n : ℕ} {h A B R : ℝ}

def Jets (a : ℝ → ℂ) (n : ℕ) (A R : ℝ) : Prop :=
  ∀ k ≤ n, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedDeriv k a t‖ ≤ A * R^k

lemma Jets.product (ha : Jets a n A R) (hr : Jets r n B R)
    (ua : ContDiff ℝ ∞ a) (ur : ContDiff ℝ ∞ r)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖iteratedDeriv n (a * r) t‖ ≤ 2^n * A * B * R^n := by
  rw [iteratedDeriv_mul (n:=n) (ua.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt)
    (ur.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt)]
  have hz : (∑ i ∈ range (n+1), (n.choose i:ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  refine (norm_sum_le _ _).trans ?_
  rw [← hz,sum_mul,sum_mul,sum_mul]
  refine sum_le_sum (fun i hi => ?_)
  have hu : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (ha i hu _ ht) (Nat.cast_nonneg _))
    (hr (n-i) (Nat.sub_le _ _) _ ht) (norm_nonneg _) (by positivity)).trans
    (le_of_eq ?_)
  calc
    _ = (n.choose i:ℝ) * A * B * (R^i * R^(n-i)) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hu]

lemma Jets.next (ha : Jets a (n+1) A R) (hr : Jets r (n+1) B R)
    (ua : ContDiff ℝ ∞ a) (ur : ContDiff ℝ ∞ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    Jets (deriv (a * r)) n (2^(n+1) * A * B * R) R := by
  intro k hk t ht
  rw [← iteratedDeriv_succ']
  have hs : k+1 ≤ n+1 := by omega
  have hu : Jets a (k+1) A R := fun i hi => ha i (hi.trans hs)
  have hv : Jets r (k+1) B R := fun i hi => hr i (hi.trans hs)
  refine (hu.product hv ua ur hA hR t ht).trans ?_
  rw [pow_succ' R,← mul_assoc]
  gcongr
  norm_num

def chart (a : ℝ → ℂ) (p : ℝ → ℝ) (h : ℝ) :=
  ∫ t in (0:ℝ)..1, signal a p h t

lemma products (ha : Amplitude a) (hr : ContDiff ℝ ∞ r) :
    Amplitude (a * r) where
  smooth := ha.smooth.mul hr
  low := by filter_upwards [ha.low] with t ht; simp [ht]
  high := by filter_upwards [ha.high] with t ht; simp [ht]

lemma chart_step (ha : Amplitude a) (hr : ContDiff ℝ ∞ r) (hp : ContDiff ℝ ∞ p)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, r t * ↑(deriv p t) = 1) (hh : 0 < h) :
    ‖chart a p h‖ = h * ‖chart (deriv (a * r)) p h‖ := by
  let b := signal (a*r) p h
  let c := signal (deriv (a*r)) p h
  let z := (h:ℂ)⁻¹ * Complex.I
  have hx := products ha hr
  have hc : Continuous c := hx.derivative.continuous hp h
  have hu := ha.continuous hp h
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt b (c t + z * signal a p h t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hs : signal (shifted (a*r) p) p h t = Complex.I * signal a p h t := by
      rw [signal,shifted,Pi.mul_apply,mul_assoc (a t) (r t) _,he t ht,mul_one,signal]
      ring
    have hd' := hx.signal_deriv hp h t
    rw [hs,← mul_assoc] at hd'
    exact hd'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=b) (f':=fun t => c t + z*signal a p h t) hd
    ((hc.add (continuous_const.mul hu)).intervalIntegrable (0:ℝ) 1)
  have h₁ : b 1 = 0 := by simp [b,signal,hx.high.self_of_nhds]
  have h₀ : b 0 = 0 := by simp [b,signal,hx.low.self_of_nhds]
  have hz : Continuous (fun t => z * signal a p h t) := continuous_const.mul hu
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hz.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,h₁,h₀,sub_zero] at hi
  have hl : chart (deriv (a*r)) p h = -(z * chart a p h) :=
    eq_neg_of_add_eq_zero_left hi
  rw [hl,norm_neg,norm_mul,show ‖z‖ = h⁻¹ by simp [z,abs_of_pos hh],
    ← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]

theorem chart_bound (ha : Amplitude a) (hr : ContDiff ℝ ∞ r) (hp : ContDiff ℝ ∞ p)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, r t * ↑(deriv p t) = 1) (hh : 0 < h)
    (ua : Jets a n A R) (ur : Jets r n B R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ‖chart a p h‖ ≤ A * (2^n * B * R * h)^n := by
  induction n generalizing a A with
  | zero =>
    have hi : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖signal a p h t‖ ≤ A := by
      rw [Set.uIoc_of_le zero_le_one]
      intro t ht
      rw [signal,norm_mul,norm_phase,mul_one]
      simpa using ua 0 le_rfl t ⟨ht.1.le,ht.2⟩
    simpa [chart] using intervalIntegral.norm_integral_le_of_norm_le_const hi
  | succ n ih =>
    have hv : Jets r n B R := fun i hi => ur i (by omega)
    have ht := ua.next ur ha.smooth hr hA hB hR
    have hu := ih (products ha hr).derivative ht hv (by positivity)
    rw [chart_step ha hr hp he hh]
    refine (mul_le_mul_of_nonneg_left hu hh.le).trans ?_
    calc
      _ ≤ h * (2^(n+1)*A*B*R * (2^(n+1)*B*R*h)^n) := by gcongr <;> first | omega | norm_num
      _ = _ := by rw [pow_succ (_ * h)]; ring

end Polygon.Hexagon.Packet.Strict
