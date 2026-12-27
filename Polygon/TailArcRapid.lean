import Polygon.TailArcSecant
import Polygon.ShapeRate

/-! # Uniform control of derivatives of consecutive differences -/
noncomputable section
namespace Polygon.Tail.Arc
open Set Filter Topology ShapeRate
open scoped ContDiff

def step (n : ℕ) := ((n:ℝ)+1)⁻¹

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
lemma step_bound (n : ℕ) : step n ≤ 1 := by
  unfold step
  exact inv_le_one_of_one_le₀ (by simp)
lemma step_next (n : ℕ) : step (n+1) ≤ step n := by
  unfold step
  gcongr
  simp
lemma step_zero : Tendsto step atTop (𝓝 (0:ℝ)) := by
  unfold step
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
lemma step_right : Tendsto step atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨step_zero,Eventually.of_forall step_pos⟩

def Rapid (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ n in atTop, ∀ x ∈ segment, ‖F n x‖ ≤ step n ^ p

variable {F : ℕ → ℝ → ℝ}

lemma Rapid.diff (hf : Rapid F) : Rapid (fun n => F (n+1) - F n) := by
  intro p
  filter_upwards [hf (p+1), (tendsto_add_atTop_nat 1).eventually (hf (p+1)),
    step_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n h₁ h₂ h₃ x hx
  have hp := step_pos n
  have hq := step_pos (n+1)
  change step n ≤ 1/2 at h₃
  refine (norm_sub_le _ _).trans ((add_le_add (h₂ x hx) (h₁ x hx)).trans ?_)
  have hle := pow_le_pow_left₀ hq.le (step_next n) (p+1)
  refine (add_le_add_left hle _).trans ?_
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left h₃ (pow_nonneg hp.le p)]

lemma Rapid.derive (hf : Rapid F) (hd : ∀ n, DifferentiableOn ℝ (F n) segment)
    (hd' : ∀ n, DifferentiableOn ℝ (derivWithin (F n) segment) segment)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ x ∈ segment,
      ‖derivWithin (derivWithin (F n) segment) segment x‖ ≤ B * ((step n)⁻¹)^2) :
    Rapid (fun n => derivWithin (F n) segment) := by
  obtain ⟨B,hB,hb⟩ := hb
  intro p
  have ht : Tendsto (fun n => (B+2)*step n) atTop (𝓝 0) := by
    simpa using step_zero.const_mul (B+2)
  filter_upwards [hf ((p+1)+(p+3)),ht.eventually (ge_mem_nhds zero_lt_one),
    step_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn he hs x hx
  have hp := step_pos n
  have hr : step n ^ (p+3) ≤ 1/2 :=
    (pow_le_of_le_one hp.le (step_bound n) (by omega : p+3 ≠ 0)).trans hs
  refine (secant (hd n) (hd' n) (by positivity : 0 ≤ B * ((step n)⁻¹)^2)
    (hn) (hb n) hx (by positivity) hr).trans ?_
  calc
    _ = ((B+2)*step n) * step n ^ p := by
      rw [pow_add,pow_succ,pow_add]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hp.le _) he

lemma rapid_of_exp {b A : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, ∀ x ∈ segment, ‖F n x‖ ≤ A*damp b (step n)) : Rapid F := by
  intro p
  have ht := ((damp_limit hb p).comp step_right).const_mul A
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (ge_mem_nhds zero_lt_one)] with n hn he x hx
  refine (hn x hx).trans ?_
  have hp := step_pos n
  rw [← div_le_one (by positivity : 0 < step n ^ p),div_eq_mul_inv,← inv_pow,mul_assoc]
  exact he

end Polygon.Tail.Arc
