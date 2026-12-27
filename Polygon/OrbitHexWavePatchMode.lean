import Polygon.OrbitHexWavePatchCost

/-! Exact mode identity after removing the truncation and sending
the exponential weight to infinity. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical Spectral
open scoped RealInnerProductSpace

variable {K Q : Body} {χ φ : Plane → ℝ} {d T : ℝ} (B : Multiplier χ)
    (S : Shared K Q χ) (P : Layer χ φ d)

lemma continuous_form (i : ℕ) (Q : Body) :
    Continuous (fun z => form B z i Q) :=
  continuous_id.inner continuous_const

include S P in
theorem estimate (ht : 0 ≤ T) (i : ℕ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hg : ∀ p, ‖Polygon.Strict.grad χ p‖ ≤ L) (A : Multiplier (weight φ (2*a)))
    (v : Mass K) (r : ℂ →L[ℝ] ℝ) :
    |form B (part K r (propagate K T v)) i Q -
      cos (T*speed Q i) * form B (part K r v) i Q| ≤
      L * (exp (a*(T-d)) * (exp T * mass A (part K r v) + size (b Q i))) * T := by
  have he := truncate_tendsto K v
  have hf := (continuous_form B i Q).comp (part K r).continuous
  have h₀ := hf.continuousAt.tendsto.comp he
  have h₁ := (hf.comp (propagate K T).continuous).continuousAt.tendsto.comp he
  have hm := ((mass_continuous A).comp (part K r).continuous).continuousAt.tendsto.comp he
  refine le_of_tendsto_of_tendsto
    ((h₁.sub (h₀.const_mul (cos (T*speed Q i)))).abs)
    (((((hm.const_mul (exp T)).add_const (size (b Q i))).const_mul
      (exp (a*(T-d)))).const_mul L).mul_const T) ?_
  filter_upwards with n
  have hs := small_finite B S P ht i ha hL hg A
    (fun j => r ((basis K).repr v j)) (Finset.range n)
  rw [← cosine_component,← cosine_component,propagate_zero] at hs
  exact hs

include S P in
theorem mode (ht : |T| < d) (i : ℕ) (v : Mass K) (r : ℂ →L[ℝ] ℝ)
    (hv : ∀ᵐ x ∂volume, 0 < φ x → v.val x = 0) :
    form B (part K r (propagate K T v)) i Q = cos (T*speed Q i) * form B (part K r v) i Q := by
  obtain ⟨L,hL,hg⟩ := bounded_compact (S.smooth.cd.continuous_fderiv (by simp)) (S.smooth.cp.fderiv ℝ)
  have hg' (x : Plane) : ‖Polygon.Strict.grad χ x‖ ≤ L :=
    (Polygon.Strict.grad_norm χ x).le.trans (hg x)
  have h₀ : ∀ᵐ x ∂volume, 0 < φ x → part K r v x = 0 := by
    filter_upwards [hv,part_ae K r v] with x hx he hp
    rw [he,hx hp,map_zero]
  let E := exp |T| * ‖part K r v‖^2 + size (b Q i)
  have hz : Tendsto (fun a : ℝ => L * (exp (a*(|T|-d)) * E) * |T|) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr ht))).mul_const E).const_mul L).mul_const |T|
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  obtain ⟨A⟩ := multiplier (weight_smooth P.smooth (2*a))
  have he := estimate B S P (abs_nonneg T) i ha hL hg' A v r
  have hc : cos (|T| *speed Q i) = cos (T*speed Q i) := by
    rcases le_total 0 T with hp|hp
    · rw [abs_of_nonneg hp]
    rw [abs_of_nonpos hp,neg_mul,Real.cos_neg]
  rw [propagate_abs,hc] at he
  have hu := mass_upper A (by positivity) h₀
  rw [mul_zero,Real.exp_zero,one_mul] at hu
  refine he.trans ?_
  unfold E
  gcongr

end Polygon.Hexagon.Packet.Energy.Patch
