import Polygon.OrbitSquareFourier

/-! # Spectral multiplier bound for the reduced inverse

At a resonance the multiplier is zero. Off the resonance, the
integer gap controls the ratio in the energy norm. -/
noncomputable section
namespace Polygon.Square
open Real

def ratio (m n : ℕ) (k : Mode) := level k / (level k - Frequency m n)

lemma ratio_bound (m n : ℕ) (k : Mode) :
    |ratio m n k| ≤ 1 + energy m n := by
  have hp : 0 ≤ energy m n := by unfold energy; positivity
  let a := (k.1+1)^2 + (k.2+1)^2
  let b := m^2+n^2
  have ha : level k = π^2 * (a:ℝ) := by simp [a, level, Frequency, energy]
  have hb : Frequency m n = π^2 * (b:ℝ) := by simp [b, Frequency, energy]
  have hb' : energy m n = (b:ℝ) := by simp [b,energy]
  unfold ratio
  rw [ha, hb, ← mul_sub, mul_div_mul_left _ _ (by positivity : π^2 ≠ 0), hb']
  rcases lt_trichotomy a b with h|h|h
  · have h' : (a:ℝ) + 1 ≤ b := by exact_mod_cast Nat.add_one_le_iff.mpr h
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg a), abs_of_neg (by linarith)]
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  · simp [h]; positivity
  · have h' : (b:ℝ) + 1 ≤ a := by exact_mod_cast Nat.add_one_le_iff.mpr h
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg a), abs_of_pos (by linarith)]
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) b]

namespace System
open InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable [CompleteSpace E] (D : System R B I)


variable (m n : ℕ) (L : E →L[ℝ] ℝ)

lemma coeff_energy :
    Summable (fun k => ‖L (D.normSine k)‖^2) := by
  apply (D.normSine_pair.inner_products_summable ((toDual ℝ E).symm L)).congr
  intro k
  rw [real_inner_comm, toDual_symm_apply]

lemma multiplier_summable :
    Summable (fun k => (ratio m n k * L (D.normSine k)) • D.normSine k) := by
  apply (D.normSine_pair.orthogonalFamily.summable_iff_norm_sq_summable
    (fun k => ratio m n k * L (D.normSine k))).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    _ ((D.coeff_energy L).mul_left ((1+Square.energy m n)^2))
  intro k
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact ratio_bound m n k) 2)
    (sq_nonneg _)

/-- The reduced inverse applied to a continuous functional. -/
def reduced : E := ∑' k, (ratio m n k * L (D.normSine k)) • D.normSine k

theorem reduced_series :
    HasSum (fun k => (L (D.sine k) / (level k - Frequency m n)) • D.sine k)
      (D.reduced m n L) := by
  apply (D.multiplier_summable m n L).hasSum.congr_fun
  intro k
  rw [normSine, map_smul, smul_eq_mul, smul_smul, ratio]
  congr 1
  rw [show ∀ a b x y : ℝ, a / b * (x * y) * x = (a * (x*x)) * y / b by
    intros; simp only [div_eq_mul_inv]; ring,
    ← mul_inv, Real.mul_self_sqrt (level_pos k).le, mul_inv_cancel₀ (level_pos k).ne', one_mul]

end System
end Polygon.Square
