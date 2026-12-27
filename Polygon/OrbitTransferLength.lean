import Polygon.OrbitTransferPhase
import Polygon.OrbitTransferTaylor

/-! The length error on the whole rescaled segment follows from a
second derivative at the reference configuration. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Wave MeasureTheory Finset Metric
open scoped ContDiff

lemma quadratic {f : ℝ → ℝ} {L v : ℝ} (hs : ContDiffAt ℝ 2 f 0)
    (h₀ : f 0 = L) (hv : HasDerivAt f v 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖f (h*s) - L - h * (s*v)‖ ≤ C * h^2 := by
  let a := coeff f 0 2
  have hu : ContDiffAt ℝ ((2:ℕ) : WithTop ℕ∞) f 0 := by simpa using hs
  have ht := (taylor hu).bound one_pos
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨1 + ‖a‖,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with h hp hh s hs'
  change 0 < h at hp
  have h₁ : 0 ≤ h*s := mul_nonneg hp.le hs'.1
  have h₂ : h*s ≤ h := mul_le_of_le_one_right hp.le hs'.2
  have hx := he (y := h*s) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg h₁]; exact h₂.trans_lt hh)
  have hh' : ‖f (h*s) - (L + v * (h*s) + a * (h*s)^2)‖ ≤ (h*s)^2 := by
    have c₀ : coeff f 0 0 = L := by simp [coeff,h₀]
    have c₁ : coeff f 0 1 = v := by simp [coeff,hv.deriv]
    simpa only [sum_range_succ,sum_range_zero,zero_add,c₀,c₁,sub_zero,pow_zero,pow_one,
      mul_one,one_mul,Real.norm_of_nonneg (sq_nonneg _)] using hx
  have heq : f (h*s) - L - h*(s*v) =
      (f (h*s) - (L + v*(h*s) + a*(h*s)^2)) + a*(h*s)^2 := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (add_le_add hh' le_rfl).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ _) (by positivity)


variable {E Γ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Γ]
    (b : Band) (d : ℕ) (w : Γ → ℝ) (ξ : Γ → Dual ℝ E)
    (length : Γ → E → ℝ) (L : ℝ)

theorem from_derivatives {B : ℝ → E → ℝ} {p : ℝ}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (B h) 0)
    (h₀ : ∀ i, length i 0 = L)
    (h₂ : ∀ i (x : E), ContDiffAt ℝ 2 (fun t : ℝ => length i (t • x)) 0)
    (hv : ∀ i (x : E), HasDerivAt (fun t : ℝ => length i (t • x)) (ξ i x) 0)
    (hr : ∀ x, Wave.Small (fun h => B h ∘ line x - travelling b d w length L x h))
    (hd : ∀ x, Wave.Loss p (fun h => B h ∘ line x - modelLine w ξ b d x)) :
    Wave.Estimates B w ξ b d p := by
  apply from_length b d w ξ length L hs _ hr hd
  intro x i
  simpa only [mul_smul,map_smul,smul_eq_mul] using
    quadratic (h₂ i x) (L := L) (by simpa only [zero_smul] using h₀ i) (hv i x)

end Transfer
end Polygon
