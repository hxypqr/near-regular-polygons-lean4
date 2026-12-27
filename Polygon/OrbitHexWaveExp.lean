import Polygon.TailGram

/-! Operator exponential on a complex Hilbert space. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Tail ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exp_norm_le [Nontrivial F] (X : Operators F) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have hs := NormedSpace.norm_expSeries_summable' (𝕂:=ℂ) X
  have ht := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ‖X‖
  rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) X).tsum_eq,
    Real.exp_eq_exp_ℝ,← ht.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum ?_ hs ht.summable)
  intro n
  rw [norm_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

theorem exp_eigen {T : Operators F} {y : F} {d : ℂ} (hT : T y = d • y) :
    NormedSpace.exp T y = Complex.exp d • y := by
  have hp (n : ℕ) : (T^n) y = d^n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T ((T ^ n) y) = _
      rw [ih,map_smul,hT,smul_smul,pow_succ]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) T).mapL
    (ContinuousLinearMap.apply ℂ F y)
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) d).smul_const y
  rw [Complex.exp_eq_exp_ℂ]
  simp only [apply_apply,smul_apply,hp,smul_smul] at hs
  exact hs.unique ht

end Polygon.Hexagon.Packet
