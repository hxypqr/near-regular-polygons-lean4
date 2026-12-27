import Polygon.CornerRateTail
import Polygon.CornerRateLoop

/-! Reduction to Schilder's ordinary closed-set upper bound for Brownian
motion, with the upper bound stated in exponential form. Pinning the
process is continuous and subtracts a nonnegative endpoint energy. -/

noncomputable section
namespace Polygon.CornerRate
open MeasureTheory Set Filter Topology Metric Real ShapeRate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a t : ℝ}

def endpoint : Icc (0:ℝ) 1 := ⟨1,by simp⟩

def pin (γ : BridgePath) : BridgePath :=
  ⟨fun u => γ u - u.val • γ endpoint,by fun_prop⟩

lemma continuous_pin : Continuous pin := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : BridgePath × Icc (0:ℝ) 1 =>
    z.1 z.2 - z.2.val • z.1 endpoint)
  fun_prop

lemma pin_scale (γ : BridgePath) (s : ℝ) : pin (s • γ) = s • pin γ := by
  ext u : 1
  change s • γ u - u.val • (s • γ endpoint) = s • (γ u - u.val • γ endpoint)
  rw [smul_sub,smul_comm u.val s]

lemma fail_scaled_iff (ht : 0 < t) (γ : BridgePath) :
    sqrt (2*t) • γ ∈ Fail a ↔ ¬Fits a t (range γ) := by
  have hs : 0 < sqrt (2*t) := by positivity
  apply not_congr
  constructor
  · rintro ⟨c,r,hr,hsub,ha⟩
    refine ⟨(sqrt (2*t))⁻¹ • c, r / sqrt (2*t),by positivity,?_,?_⟩
    · rintro _ ⟨u,rfl⟩
      have h := mem_closedBall.mp (hsub (mem_range_self u))
      rw [mem_closedBall,le_div_iff₀' hs,← Real.norm_of_nonneg hs.le,← dist_smul₀,
        Real.norm_of_nonneg hs.le,smul_inv_smul₀ hs.ne']
      exact h
    · rw [mul_assoc,mul_div_cancel₀ _ hs.ne']
      exact ha
  · rintro ⟨c,r,hr,hsub,ha⟩
    refine ⟨sqrt (2*t) • c, sqrt (2*t) * r,by positivity,?_,by rwa [← mul_assoc]⟩
    rintro _ ⟨u,rfl⟩
    rw [mem_closedBall,ContinuousMap.smul_apply,dist_smul₀,Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hsub (mem_range_self u))) hs.le

lemma subtract_endpoint {v : ℝ → Plane} {c : Plane}
    (hv : IntervalIntegrable v volume 0 1)
    (he : IntervalIntegrable (fun t => ‖v t‖^2) volume 0 1)
    (h : (∫ x in (0:ℝ)..1, v x) = c) :
    IntervalIntegrable (fun x => ‖v x - c‖^2) volume 0 1 ∧
    action (fun x => v x - c) = action v - ‖c‖^2/4 := by
  have h₁ : IntervalIntegrable (fun x => inner ℝ c (v x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hv ⊢
    exact (innerSL ℝ c).integrable_comp hv
  have h₂ : IntervalIntegrable (fun _ : ℝ => ‖c‖^2) volume 0 1 := intervalIntegrable_const
  have h₃ : (∫ x in (0:ℝ)..1, inner ℝ c (v x)) = ‖c‖^2 := by
    have hh := (innerSL ℝ c).intervalIntegral_comp_comm hv
    rw [h,innerSL_apply_apply,real_inner_self_eq_norm_sq] at hh
    exact hh
  unfold action
  have hs (x : ℝ) : ‖v x - c‖^2 = ‖v x‖^2 - 2 * inner ℝ c (v x) + ‖c‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm]
  simp_rw [hs]
  refine ⟨(he.sub (h₁.const_mul 2)).add h₂,?_⟩
  rw [intervalIntegral.integral_add (he.sub (h₁.const_mul 2)) h₂,
    intervalIntegral.integral_sub he (h₁.const_mul 2),intervalIntegral.integral_const_mul,
    h₃,intervalIntegral.integral_const,sub_zero,one_smul]
  ring

lemma pin_action (ha : 0 < a) {γ : BridgePath} (hγ : pin γ ∈ Fail a)
    {v : ℝ → Plane} (hv : IntervalIntegrable v volume 0 1)
    (he : IntervalIntegrable (fun t => ‖v t‖^2) volume 0 1)
    (h : ∀ t, γ t = ∫ x in (0:ℝ)..t.val, v x) :
    a^2 ≤ action v := by
  let c := γ endpoint
  have hc : (∫ x in (0:ℝ)..1, v x) = c := (h endpoint).symm
  obtain ⟨he',hcost⟩ := subtract_endpoint hv he hc
  have hpin (t : Icc (0:ℝ) 1) :
      pin γ t = ∫ x in (0:ℝ)..t.val, v x - c := by
    have ht := hv.mono_set (c:=0) (d:=t.val)
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) t.property)
    rw [intervalIntegral.integral_sub ht intervalIntegrable_const,intervalIntegral.integral_const,
      sub_zero,← h t]
    rfl
  have hend : (∫ x in (0:ℝ)..1, v x - c) = 0 := by
    rw [intervalIntegral.integral_sub hv intervalIntegrable_const,intervalIntegral.integral_const,
      sub_zero,one_smul,hc,sub_self]
  have hh := loop_action ha (pin γ) hγ (hv.sub intervalIntegrable_const) he' hpin hend
  rw [hcost] at hh
  exact hh.trans (sub_le_self _ (by positivity))

/-- Schilder's closed-set upper bound for paths starting at zero.
The action is ∫‖v‖²/4, for dilation by √(2t) at speed 1/t. -/
def SchilderUpper (μ : Measure Ω) (W : Ω → BridgePath) : Prop :=
  ∀ F : Set BridgePath, IsClosed F → ∀ b d : ℝ, 0 < b → b < d →
    (∀ γ ∈ F, ∀ v : ℝ → Plane, IntervalIntegrable v volume 0 1 →
      IntervalIntegrable (fun t => ‖v t‖^2) volume 0 1 →
      (∀ t, γ t = ∫ x in (0:ℝ)..t.val, v x) → d ≤ action v) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), μ.real {ω | sqrt (2*t) • W ω ∈ F} ≤ damp b t

def PathMeasurable (W : Ω → BridgePath) : Prop :=
  ∀ F : Set BridgePath, IsClosed F → MeasurableSet (W ⁻¹' F)

theorem disk_upper_of_schilder (ha : 0 < a) (W : Ω → BridgePath)
    (hm : PathMeasurable W) (hp : SchilderUpper μ W) :
    DiskUpper μ (fun ω => range (pin (W ω))) a := by
  intro b hb hba
  have hc := (fail_closed a).preimage continuous_pin
  have h := hp _ hc b _ hb hba (fun _ hγ _ hv he hx => pin_action ha hγ hv he hx)
  filter_upwards [self_mem_nhdsWithin,h] with t (ht : 0 < t) hs
  have heq : bad (fun ω => range (pin (W ω))) a t =
      (fun ω => sqrt (2*t) • W ω) ⁻¹' (pin ⁻¹' Fail a) := by
    ext ω
    rw [mem_preimage,mem_preimage,pin_scale,fail_scaled_iff ht]
    rfl
  rw [heq]
  exact ⟨hm _ (hc.preimage (show Continuous (fun γ : BridgePath => sqrt (2*t) • γ) by fun_prop)),hs⟩

end Polygon.CornerRate
