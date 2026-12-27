import Polygon.TailTrace

/-! Cyclicity for an operator similar to a diagonal one with
square-summable entries. Both orders of summation are justified. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def mixed (b : HilbertBasis ℕ ℂ E) (U V : E →L[ℂ] E)
    (d : ℕ → ℂ) (p : ℕ × ℕ) :=
  d p.1 ^ 2 * ⟪b p.2,U (b p.1)⟫_ℂ * ⟪b p.1,V (b p.2)⟫_ℂ

def load (b : HilbertBasis ℕ ℂ E) (U : E →L[ℂ] E)
    (d : ℕ → ℂ) (p : ℕ × ℕ) :=
  ‖d p.1‖ ^ 2 * ‖⟪b p.2,U (b p.1)⟫_ℂ‖ ^ 2

omit [CompleteSpace E] in
lemma load_finite (b : HilbertBasis ℕ ℂ E) (U : E →L[ℂ] E)
    {d : ℕ → ℂ} (hd : Summable (fun j => ‖d j‖ ^ 2)) :
    Summable (load b U d) := by
  refine (summable_prod_of_nonneg (fun p => show 0 ≤ load b U d p by
    unfold load; positivity)).mpr ⟨fun i => ?_,?_⟩
  · exact (b.orthonormal.inner_products_summable (U (b i))).mul_left (‖d i‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by unfold load; positivity)
    (fun i => ?_) (hd.mul_right (‖U‖ ^ 2))
  simp only [load,tsum_mul_left]
  have hn := U.le_opNorm (b i)
  rw [b.orthonormal.norm_eq_one i,mul_one] at hn
  exact mul_le_mul_of_nonneg_left ((b.orthonormal.tsum_inner_products_le _).trans
    (pow_le_pow_left₀ (norm_nonneg _) hn 2)) (by positivity)

lemma mixed_summable (b : HilbertBasis ℕ ℂ E) (U V : E →L[ℂ] E)
    {d : ℕ → ℂ} (hd : Summable (fun j => ‖d j‖ ^ 2)) :
    Summable (mixed b U V d) := by
  refine Summable.of_norm_bounded ((load_finite b U hd).add (load_finite b (adjoint V) hd)) ?_
  rintro ⟨j,i⟩
  simp only [mixed,load,norm_mul,norm_pow,adjoint_inner_right,
    norm_inner_symm (V (b i)) (b j)]
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (‖⟪b i,U (b j)⟫_ℂ‖ - ‖⟪b j,V (b i)⟫_ℂ‖)]

end Polygon.Tail
