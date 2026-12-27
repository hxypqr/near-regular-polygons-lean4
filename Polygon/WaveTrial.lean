import Polygon.WaveJet

/-! Actual rescaled spectral test and truncation at the highest degree detected. -/
noncomputable section
namespace Polygon.Wave
open Module Finset Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d k : ℕ}

def jet (k : ℕ) (F : E → ℝ) : E → ℝ := ∑ j ∈ range (k+1), part F j

def trial (d : ℕ) (B : ℝ → E → ℝ) (h : ℝ) (x : E) := h^d * B h (h⁻¹ • x)

lemma part_trial {B : ℝ → E → ℝ} {h : ℝ} (hh : h ≠ 0) (j : ℕ) (hj : j ≤ d)
    (hs : ContDiffAt ℝ (j:ℕ) (B h) 0) (x : E) :
    part (trial d B h) j x = h^(d-j) * part (B h) j x := by
  have htr : ContDiffAt ℝ (j:ℕ) (trial d B h) 0 := by
    have g : ContDiffAt ℝ (j:ℕ) (fun x : E => h⁻¹ • x) 0 := by fun_prop
    have h' : ContDiffAt ℝ (j:ℕ) (B h) (h⁻¹ • (0 : E)) := by simpa using hs
    exact contDiffAt_const.mul (h'.comp _ g)
  have he : trial d B h ∘ line x = h^d • (B h ∘ line (h⁻¹ • x)) := by
    funext t
    simp only [Function.comp_apply, trial, line_apply, Pi.smul_apply, smul_eq_mul]
    rw [smul_comm h⁻¹ t]
  rw [← coeff_line htr, he, coeff, iteratedDerivWithin_const_smul
    (Set.left_mem_Icc.mpr zero_le_one) (uniqueDiffOn_Icc zero_lt_one)
    _ (smooth_line hs (h⁻¹ • x)).contDiffWithinAt, smul_eq_mul, mul_div_assoc]
  change h^d * coeff (B h ∘ line (h⁻¹ • x)) j = _
  rw [coeff_line hs, part_smul, ← mul_assoc, inv_pow, ← pow_sub₀ _ hh hj]

lemma jet_trial {B : ℝ → E → ℝ} {h : ℝ} (hh : h ≠ 0)
    (hs : ContDiffAt ℝ ∞ (B h) 0) :
    jet d (trial d B h) = rescaled d (fun x => part (B x)) h := by
  funext x
  rw [jet, Finset.sum_apply, rescaled]
  apply sum_congr rfl
  intro j hj
  exact part_trial hh j (Nat.le_of_lt_succ (mem_range.mp hj)) (hs.of_le (WithTop.coe_le_coe.mpr le_top)) x

variable [FiniteDimensional ℝ E]

lemma apply_jet (Λ : Dual ℝ (E → ℝ)) (h : d ≤ k)
    (ht : ∀ j ≤ k, d < j → ∀ ξ, symbol Λ j ξ = 0) (F : E → ℝ) :
    Λ (jet k F) = Λ (jet d F) := by
  rw [jet, jet, map_sum, map_sum]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro j hj hj'
  exact kill_part Λ (ht j (Nat.le_of_lt_succ (mem_range.mp hj))
    (Nat.le_of_not_gt fun h' => hj' (mem_range.mpr h'))) F

/-- The k-jet of the spectral test and the d-truncated rescaled sum have
exactly the same value under a functional whose highest order is d. -/
theorem apply_trial (Λ : Dual ℝ (E → ℝ)) (h : d ≤ k)
    (ht : ∀ j ≤ k, d < j → ∀ ξ, symbol Λ j ξ = 0)
    {B : ℝ → E → ℝ} (hs : ∀ᶠ x in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (B x) 0) :
    (fun x => Λ (jet k (trial d B x))) =ᶠ[𝓝[>] (0:ℝ)]
      (fun x => Λ (rescaled d (fun t => part (B t)) x)) := by
  filter_upwards [self_mem_nhdsWithin, hs] with x hx hx'
  rw [apply_jet Λ h ht, jet_trial (ne_of_gt (show 0 < x from hx)) hx']

end Polygon.Wave

