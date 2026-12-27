import Polygon.WaveBand
import Polygon.WaveRescale
import Polygon.WaveRates

/-! The order-d Taylor term of the limiting diffractive profile. -/
noncomputable section
namespace Polygon.Wave
open Module Finset
open scoped ContDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Γ : Type*} [Fintype Γ]
    (W : Γ → ℝ) (ξ : Γ → Dual ℝ E) (b : Band) (d : ℕ)

/-- Real part after removing the common nonzero amplitude and the order-d phase. -/
def model (x : E) : ℝ := ∑ γ, W γ * b.profile d 0 (ξ γ x)

def modelLine (x : E) (t : ℝ) := model W ξ b d (t • x)

private def term (x : E) (γ : Γ) (t : ℝ) := W γ * b.profile d 0 (ξ γ x * t)

lemma model_line_sum (x : E) :
    modelLine W ξ b d x = ∑ γ, term W ξ b d x γ := by
  funext t
  simp only [modelLine, model, term, map_smul, smul_eq_mul, Finset.sum_apply]
  apply sum_congr rfl
  intro γ _
  rw [mul_comm t]

omit [Fintype Γ] in
private lemma term_smooth (x : E) (γ : Γ) :
    ContDiff ℝ ∞ (term W ξ b d x γ) := by
  unfold term
  have hf := b.profile_smooth d
  fun_prop

theorem model_smooth (x : E) : ContDiff ℝ ∞ (modelLine W ξ b d x) := by
  rw [model_line_sum]
  rw [show (∑ γ, term W ξ b d x γ) = (fun t => ∑ γ, term W ξ b d x γ t) by
    funext t; rw [Finset.sum_apply]]
  exact ContDiff.sum (fun γ _ => term_smooth W ξ b d x γ)

def amplitude := iteratedDeriv d (b.profile d 0) 0 / d.factorial

theorem amplitude_pos : 0 < amplitude b d :=
  div_pos (b.profile_top_pos d) (by positivity)

theorem model_coeff (x : E) :
    coeff (modelLine W ξ b d x) d = amplitude b d * moment W ξ d x := by
  have hd := contDiff_infty.mp (b.profile_smooth d) d
  have ht (γ : Γ) : ContDiffAt ℝ (d:ℕ) (term W ξ b d x γ) 0 :=
    (contDiff_infty.mp (term_smooth W ξ b d x γ) d).contDiffAt
  rw [coeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (contDiff_infty.mp (model_smooth W ξ b d x) d).contDiffAt (Set.left_mem_Icc.mpr zero_le_one),
    model_line_sum, iteratedDeriv_sum (fun γ _ => ht γ), Finset.sum_div,
    amplitude, moment, Finset.mul_sum]
  apply sum_congr rfl
  intro γ _
  have hc : ContDiffAt ℝ (d:ℕ) (fun t => b.profile d 0 (ξ γ x * t)) 0 := by
    fun_prop
  unfold term
  rw [iteratedDeriv_const_mul (W γ) hc, iteratedDeriv_comp_const_mul hd (ξ γ x)]
  simp only [mul_zero]
  ring

end Polygon.Wave

