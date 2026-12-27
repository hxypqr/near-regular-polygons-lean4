import Polygon.OrbitSquareMatrix

/-! Taylor coefficients of the squared splitting. The generic fourth
coefficient contains linear times cubic terms. They vanish in directions
that are invisible to first order. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology Set
open scoped ContDiff
open Wave

variable {f g Q r s : ℝ → ℝ} {B : ℝ → Mat}

lemma coeff_eq {k : ℕ} (hf : ContDiffAt ℝ k f 0) :
    coeff f k = iteratedDeriv k f 0 / k.factorial := by
  rw [coeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hf
    (left_mem_Icc.mpr zero_le_one)]

lemma coeff_sum_squares {k : ℕ} (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    coeff Q k = (iteratedDeriv k (f*f) 0 + iteratedDeriv k (g*g) 0) / k.factorial := by
  have hff : ContDiffAt ℝ k (f*f) 0 := hf.mul hf
  have hgg : ContDiffAt ℝ k (g*g) 0 := hg.mul hg
  rw [coeff_eq ((hff.add hgg).congr_of_eventuallyEq he),
    he.iteratedDeriv_eq, iteratedDeriv_add hff hgg]

theorem second (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (h₀ : f 0 = 0) (g₀ : g 0 = 0) :
    coeff Q 2 = coeff f 1 ^ 2 + coeff g 1 ^ 2 := by
  rw [coeff_sum_squares he hf hg, iteratedDeriv_mul hf hf, iteratedDeriv_mul hg hg,
    coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) f 0),
    coeff_eq (hg.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) g 0)]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial, h₀, g₀]
  ring

theorem third (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0)
    (h₀ : f 0 = 0) (g₀ : g 0 = 0) :
    coeff Q 3 = 2 * (coeff f 1 * coeff f 2 + coeff g 1 * coeff g 2) := by
  rw [coeff_sum_squares he hf hg, iteratedDeriv_mul hf hf, iteratedDeriv_mul hg hg,
    coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) f 0),
    coeff_eq (hg.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) g 0),
    coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (2:ℕ) f 0),
    coeff_eq (hg.of_le (by norm_num) : ContDiffAt ℝ (2:ℕ) g 0)]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial, h₀, g₀]
  ring

theorem fourth (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (h₀ : f 0 = 0) (g₀ : g 0 = 0) :
    coeff Q 4 = coeff f 2 ^ 2 + coeff g 2 ^ 2 +
      2 * (coeff f 1 * coeff f 3 + coeff g 1 * coeff g 3) := by
  rw [coeff_sum_squares he hf hg, iteratedDeriv_mul hf hf, iteratedDeriv_mul hg hg,
    coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) f 0),
    coeff_eq (hg.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) g 0),
    coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (2:ℕ) f 0),
    coeff_eq (hg.of_le (by norm_num) : ContDiffAt ℝ (2:ℕ) g 0),
    coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (3:ℕ) f 0),
    coeff_eq (hg.of_le (by norm_num) : ContDiffAt ℝ (3:ℕ) g 0)]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial, h₀, g₀]
  ring

theorem fourth_flat (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (h₀ : f 0 = 0) (g₀ : g 0 = 0) (h₁ : coeff f 1 = 0) (g₁ : coeff g 1 = 0) :
    coeff Q 4 = coeff f 2 ^ 2 + coeff g 2 ^ 2 := by
  rw [fourth he hf hg h₀ g₀, h₁, g₁]
  ring

theorem Family.coefficients (he : Family B r s 0) (hc : r 0 = s 0)
    (hd : ∀ i j, ContDiffAt ℝ 4 (fun t => B t i j) 0) :
    coeff (discriminant r s) 2 = coeff (h ∘ B) 1 ^ 2 + coeff (a ∘ B) 1 ^ 2 ∧
    coeff (discriminant r s) 3 =
      2 * (coeff (h ∘ B) 1 * coeff (h ∘ B) 2 + coeff (a ∘ B) 1 * coeff (a ∘ B) 2) ∧
    coeff (discriminant r s) 4 = coeff (h ∘ B) 2 ^ 2 + coeff (a ∘ B) 2 ^ 2 +
      2 * (coeff (h ∘ B) 1 * coeff (h ∘ B) 3 + coeff (a ∘ B) 1 * coeff (a ∘ B) 3) := by
  have hf : ContDiffAt ℝ 4 (h ∘ B) 0 := ((hd 0 0).sub (hd 1 1)).div_const _
  have hg : ContDiffAt ℝ 4 (a ∘ B) 0 := hd 0 1
  have ⟨h₀,g₀⟩ := he.collision hc
  exact ⟨second he.formula (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) h₀ g₀,
    third he.formula (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) h₀ g₀,
    fourth he.formula hf hg h₀ g₀⟩

end Polygon.Square.MatrixSplit
