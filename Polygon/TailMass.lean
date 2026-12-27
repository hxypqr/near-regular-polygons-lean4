import Polygon.GapCut

/-! The compact mass embedding has fourth-power summable singular
values. The two-sided weighted matrix of a bounded operator is
Hilbert-Schmidt by the arithmetic-geometric mean inequality. -/
noncomputable section
namespace Polygon.Tail
open Real Filter Topology
open scoped InnerProductSpace

def invRoot (R : Body) (i : ℕ) := (√(eigen R i))⁻¹

lemma fourth (R : Body) : Summable (fun i => invRoot R i ^ 4) := by
  have hK := spectralSlope_pos R
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left
    (spectralSlope R ^ 2)⁻¹
  refine Summable.of_norm_bounded_eventually h ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  have h₁ : spectralSlope R * (i:ℝ) ≤ eigen R i := by linarith [eigen_linear R i]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ invRoot R i ^ 4),invRoot,
    show (4:ℕ) = 2*2 from rfl,pow_mul,inv_pow,Real.sq_sqrt (eigen_nonneg _ _),inv_pow,
    one_div,← mul_inv,← mul_pow]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h₁ 2)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {e : ℕ → E}

def loadColumn (R : Body) (e : ℕ → E) (B : E →L[ℂ] E) (p : ℕ × ℕ) :=
  invRoot R p.1 ^ 4 * ‖⟪e p.2,B (e p.1)⟫_ℂ‖ ^ 2

omit [CompleteSpace E] in
lemma column_bound (R : Body) (he : Orthonormal ℂ e) (B : E →L[ℂ] E) (i : ℕ) :
    ∑' j, loadColumn R e B (i,j) ≤ invRoot R i ^ 4 * ‖B‖ ^ 2 := by
  simp only [loadColumn]
  rw [tsum_mul_left]
  have hn := B.le_opNorm (e i)
  rw [he.norm_eq_one i,mul_one] at hn
  exact mul_le_mul_of_nonneg_left ((he.tsum_inner_products_le _).trans
    (pow_le_pow_left₀ (norm_nonneg _) hn 2)) (by positivity)

omit [CompleteSpace E] in
lemma load_summable (R : Body) (he : Orthonormal ℂ e) (B : E →L[ℂ] E) :
    Summable (loadColumn R e B) ∧
    ∑' p, loadColumn R e B p ≤ (∑' i, invRoot R i ^ 4) * ‖B‖ ^ 2 := by
  have h := (fourth R).mul_right (‖B‖^2)
  have hrow : Summable (fun i => ∑' j, loadColumn R e B (i,j)) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by unfold loadColumn; positivity)
      (column_bound R he B) h
  have hs : Summable (loadColumn R e B) := by
    refine (summable_prod_of_nonneg (fun p => show 0 ≤ loadColumn R e B p by
      unfold loadColumn; positivity)).mpr ⟨fun i => ?_,hrow⟩
    exact (he.inner_products_summable (B (e i))).mul_left (invRoot R i ^ 4)
  refine ⟨hs,?_⟩
  rw [hs.tsum_prod,← tsum_mul_right]
  exact hrow.tsum_le_tsum (column_bound R he B) h

end Polygon.Tail
