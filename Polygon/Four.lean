import Mathlib

/-! Four-time separation of a quadratic heat jet and a cut profile.

The scale nodes are e, 1/2, 3/4 and 1.  At the earliest time only a
one-sided inequality is needed.  The comparison after division by β
also applies to a changing profile at each scale.
-/

noncomputable section
namespace Polygon
namespace Four

open Filter Real
open scoped Topology

def d₁ (e : ℝ) := -1 / ((1/2-e)*(3/4-e)*(1-e))
def d₂ (e : ℝ) := 8 / (1/2-e)
def d₃ (e : ℝ) := -16 / (3/4-e)
def d₄ (e : ℝ) := 8 / (1-e)

theorem weights (e : ℝ) :
    d₁ e = ((e-1/2)*(e-3/4)*(e-1))⁻¹ ∧
    d₂ e = ((1/2-e)*(1/2-3/4)*(1/2-1))⁻¹ ∧
    d₃ e = ((3/4-e)*(3/4-1/2)*(3/4-1))⁻¹ ∧
    d₄ e = ((1-e)*(1-1/2)*(1-3/4))⁻¹ := by
  unfold d₁ d₂ d₃ d₄
  rw [show e-1/2 = -(1/2-e) by ring,show e-3/4 = -(3/4-e) by ring,
    show e-1 = -(1-e) by ring]
  simp only [mul_inv_rev,inv_neg,div_eq_mul_inv]
  norm_num
  ring_nf
  simp

theorem signs {e : ℝ} (he : e < 1/2) :
    d₁ e < 0 ∧ 0 < d₂ e ∧ d₃ e < 0 ∧ 0 < d₄ e := by
  have h₁ : 0 < 1/2-e := by linarith
  have h₂ : 0 < 3/4-e := by linarith
  have h₃ : 0 < 1-e := by linarith
  exact ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity), div_pos (by norm_num) h₁,
    div_neg_of_neg_of_pos (by norm_num) h₂,div_pos (by norm_num) h₃⟩

def bracket (e : ℝ) (v : ℝ → ℝ) :=
  d₁ e * v e + d₂ e * v (1/2) + d₃ e * v (3/4) + d₄ e * v 1

def mass (e : ℝ) := |d₁ e| + |d₂ e| + |d₃ e| + |d₄ e|

theorem mass_nonneg (e : ℝ) : 0 ≤ mass e := by unfold mass; positivity

theorem bracket_poly {e : ℝ} (he : e < 1/2) (a b c : ℝ) :
    bracket e (fun x => a+b*x+c*x^2) = 0 := by
  have h₁ : 0 < 1/2-e := by linarith
  have h₂ : 0 < 3/4-e := by linarith
  have h₃ : 0 < 1-e := by linarith
  have h₄ : 0 < 1-e*2 := by linarith
  have h₅ : 0 < 3-e*4 := by linarith
  unfold bracket d₁ d₂ d₃ d₄
  rw [show 1/2-e = (1-e*2)/2 by ring,show 3/4-e = (3-e*4)/4 by ring]
  field_simp
  ring

theorem bracket_add (e : ℝ) (v w : ℝ → ℝ) :
    bracket e (fun x => v x + w x) = bracket e v + bracket e w := by
  unfold bracket
  ring

theorem bracket_sub (e : ℝ) (v w : ℝ → ℝ) :
    bracket e (fun x => v x - w x) = bracket e v - bracket e w := by
  unfold bracket
  ring

theorem bracket_mul (e a : ℝ) (v : ℝ → ℝ) :
    bracket e (fun x => a*v x) = a*bracket e v := by
  unfold bracket
  ring

theorem bracket_bound (e : ℝ) (v : ℝ → ℝ) (D : ℝ)
    (h₁ : |v e| ≤ D) (h₂ : |v (1/2)| ≤ D) (h₃ : |v (3/4)| ≤ D) (h₄ : |v 1| ≤ D) :
    |bracket e v| ≤ mass e * D := by
  unfold bracket mass
  calc
    _ ≤ |d₁ e * v e| + |d₂ e * v (1/2)| + |d₃ e * v (3/4)| + |d₄ e * v 1| := by
      exact (abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ _ := by
      simp only [abs_mul,add_mul]
      gcongr

def Expansion (f : ℝ → ℝ) : Prop :=
  ∃ a b c C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    |f t - (a + b*sqrt t + c*t)| ≤ C*exp (-0.30/t)

def Detection (g : ℝ → ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
    bracket e (fun x => g (x^2*T)) ≤ -exp (-0.28/T)

theorem jet_bound {e : ℝ} (he : e < 1/2) (v : ℝ → ℝ) (a b c D : ℝ)
    (h₁ : |v e - (a+b*e+c*e^2)| ≤ D)
    (h₂ : |v (1/2) - (a+b*(1/2)+c*(1/2)^2)| ≤ D)
    (h₃ : |v (3/4) - (a+b*(3/4)+c*(3/4)^2)| ≤ D)
    (h₄ : |v 1 - (a+b*1+c*1^2)| ≤ D) :
    |bracket e v| ≤ mass e * D := by
  have h := bracket_bound e (fun x => v x - (a+b*x+c*x^2)) D h₁ h₂ h₃ h₄
  rwa [bracket_sub,bracket_poly he,sub_zero] at h

theorem one_sided {e : ℝ} (he : e < 1/2) {v w : ℝ → ℝ} {β : ℝ}
    (h₁ : β*w e ≤ v e) (h₂ : v (1/2) = β*w (1/2))
    (h₃ : v (3/4) = β*w (3/4)) (h₄ : v 1 = β*w 1) :
    bracket e v ≤ β * bracket e w := by
  rw [← bracket_mul]
  unfold bracket
  rw [h₂,h₃,h₄]
  linarith only [mul_le_mul_of_nonpos_left h₁ (signs he).1.le]

theorem scaled_time {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T => x^2*T) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : ContinuousWithinAt (fun T : ℝ => x^2*T) (Set.Ioi 0) 0 := by fun_prop
    simpa using h.tendsto
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    exact mul_pos (by positivity) hT

/-- A strict exponential gap defeats any fixed multiplicative constant. -/
theorem exp_gap {a b D : ℝ} (hab : a < b) (C : ℝ) (hD : 0 < D) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), C*exp (-b/T) < D*exp (-a/T) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hab))
  have hC := ht.const_mul C
  rw [mul_zero] at hC
  filter_upwards [hC.eventually (gt_mem_nhds hD)] with T h
  change C * exp (-((b-a)*T⁻¹)) < D at h
  rw [show -b/T = -((b-a)*T⁻¹) + -a/T by ring,exp_add,← mul_assoc]
  exact mul_lt_mul_of_pos_right h (exp_pos _)

/-- The same comparison allows a factor of T on the larger side. -/
theorem exp_gap_mul {a b D : ℝ} (hab : a < b) (C : ℝ) (hD : 0 < D) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), C*exp (-b/T) < D*T*exp (-a/T) := by
  have hx := sub_pos.mpr hab
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hx)
  have hC := ht.const_mul (C / (b-a))
  rw [mul_zero] at hC
  filter_upwards [hC.eventually (gt_mem_nhds hD),self_mem_nhdsWithin] with T h (hT : 0 < T)
  change C / (b-a) * (((b-a)*T⁻¹)^1 * exp (-((b-a)*T⁻¹))) < D at h
  have h' := mul_lt_mul_of_pos_right h hT
  rw [show C / (b-a) * (((b-a)*T⁻¹)^1 * exp (-((b-a)*T⁻¹))) * T =
    C * exp (-((b-a)*T⁻¹)) by field_simp] at h'
  rw [show -b/T = -((b-a)*T⁻¹) + -a/T by ring,exp_add,← mul_assoc]
  exact mul_lt_mul_of_pos_right h' (exp_pos _)

/-- Conditions only at the four selected scales. -/
def AtNodes (e : ℝ) (P : ℝ → Prop) : Prop := P e ∧ P (1/2) ∧ P (3/4) ∧ P 1

def Contact (e β : ℝ) (v w : ℝ → ℝ) : Prop :=
  β*w e ≤ v e ∧ v (1/2) = β*w (1/2) ∧ v (3/4) = β*w (3/4) ∧ v 1 = β*w 1

theorem jet_bound_at {e T : ℝ} (h₀ : 0 < e) (he : e < 1/2) (hT : 0 < T)
    (v : ℝ → ℝ) (a b c C : ℝ) (hC : 0 ≤ C)
    (h : AtNodes e (fun x =>
      |v x - (a+b*sqrt (x^2*T)+c*(x^2*T))| ≤ C*exp (-0.30/(x^2*T)))) :
    |bracket e v| ≤ mass e * (C*exp (-0.30/T)) := by
  have haux (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
      (hu : |v x - (a+b*sqrt (x^2*T)+c*(x^2*T))| ≤ C*exp (-0.30/(x^2*T))) :
      |v x - (a+(b*sqrt T)*x+(c*T)*x^2)| ≤ C*exp (-0.30/T) := by
    rw [sqrt_mul (by positivity),sqrt_sq hx.le] at hu
    rw [show a+b*sqrt T*x+c*T*x^2 = a+b*(x*sqrt T)+c*(x^2*T) by ring]
    refine hu.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
    rw [div_le_div_iff₀ (by positivity) hT]
    have hh := mul_le_of_le_one_left hT.le (pow_le_one₀ (n := 2) hx.le hx')
    linarith
  exact jet_bound he v a (b*sqrt T) (c*T) _
    (haux e h₀ (by linarith) h.1)
    (haux _ (by norm_num) (by norm_num) h.2.1)
    (haux _ (by norm_num) (by norm_num) h.2.2.1)
    (haux _ (by norm_num) le_rfl h.2.2.2)

/-- At all sufficiently small scales there can be no contact, even if the
quadratic, β, and both profiles depend on T.  The threshold depends only
on the node parameter e and the normalized error bound C. -/
theorem uniform {e C : ℝ} (h₀ : 0 < e) (he : e < 1/2) (hC : 0 ≤ C) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (β a b c : ℝ) (v w : ℝ → ℝ), 0 < β →
      AtNodes e (fun x => |v x - (a+b*sqrt (x^2*T)+c*(x^2*T))| ≤
        (C*β)*exp (-0.30/(x^2*T))) →
      bracket e w ≤ -exp (-0.28/T) → ¬Contact e β v w := by
  have hgap := exp_gap (by norm_num : (0.28:ℝ) < 0.30) (mass e*C) zero_lt_one
  filter_upwards [hgap,self_mem_nhdsWithin] with T hg (hT : 0 < T)
  intro β a b c v w hβ hv hw hc
  have hu := one_sided he hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hl := jet_bound_at h₀ he hT v a b c _ (mul_nonneg hC hβ.le) hv
  linarith only [hu, (abs_le.mp hl).1, mul_le_mul_of_nonneg_left hw hβ.le,
    mul_lt_mul_of_pos_left hg hβ]

theorem impossible {f g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (heq : ∀ t : ℝ, 0 < t → f t = β*g t) (hf : Expansion f) (hg : Detection g) : False := by
  obtain ⟨a,b,c,C,hC,hf⟩ := hf
  obtain ⟨e,h₀,he,hg⟩ := hg
  have hu := uniform h₀ he (div_nonneg hC hβ.le)
  have all : ∀ᶠ _T in 𝓝[>] (0:ℝ), False := by
    filter_upwards [hu,hg,(scaled_time h₀).eventually hf,
      (scaled_time (by norm_num : (0:ℝ) < 1/2)).eventually hf,
      (scaled_time (by norm_num : (0:ℝ) < 3/4)).eventually hf,
      (scaled_time zero_lt_one).eventually hf,self_mem_nhdsWithin]
        with T hs hdet h₁ h₂ h₃ h₄ (hT : 0 < T)
    refine hs β a b c (fun x => f (x^2*T)) (fun x => g (x^2*T)) hβ ?_ hdet ?_
    · rw [div_mul_cancel₀ _ hβ.ne']
      exact ⟨h₁,h₂,h₃,h₄⟩
    · exact ⟨(heq _ (by positivity)).symm.le,heq _ (by positivity),heq _ (by positivity),
        heq _ (by positivity)⟩
  exact all.exists.choose_spec

end Four
end Polygon
