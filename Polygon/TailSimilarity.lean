import Polygon.TailMixed

/-! The squared resolvent trace is unchanged by bounded similarity. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (b : HilbertBasis ℕ ℂ E) (U V D : E →L[ℂ] E) {d : ℕ → ℂ}

lemma mixed_sum_first (h : ∀ x, V (U x) = x) (d : ℕ → ℂ) (j : ℕ) :
    ∑' i, mixed b U V d (j,i) = d j ^ 2 := by
  have he := b.tsum_inner_mul_inner (adjoint V (b j)) (U (b j))
  simp only [adjoint_inner_left,h] at he
  rw [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow] at he
  calc
    _ = d j ^ 2 * ∑' i, ⟪b j,V (b i)⟫_ℂ * ⟪b i,U (b j)⟫_ℂ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro i
        simp only [mixed]
        ring
    _ = _ := by rw [he,mul_one]

lemma mixed_sum_second (h : ∀ x, U (V x) = x) (hd : ∀ j, D (U (b j)) = d j • U (b j))
    (i : ℕ) : ∑' j, mixed b U V d (j,i) = ⟪b i,D (D (b i))⟫_ℂ := by
  have he := b.tsum_inner_mul_inner (adjoint (D.comp (D.comp U)) (b i)) (V (b i))
  simp only [adjoint_inner_left,comp_apply,h,hd,map_smul,inner_smul_right] at he
  refine (tsum_congr fun j => ?_).trans he
  simp only [mixed]
  ring

lemma matrix_square (X : HS) (hX : ∀ i j, X (i,j) = ⟪b i,D (b j)⟫_ℂ) :
    tracePair X X = ∑' i, ⟪b i,D (D (b i))⟫_ℂ := by
  have hh := tracePair_sum X X
  rw [← hh.tsum_eq,hh.summable.tsum_prod]
  apply tsum_congr
  intro i
  have he := b.tsum_inner_mul_inner (adjoint D (b i)) (D (b i))
  simp only [adjoint_inner_left] at he
  refine (tsum_congr fun j => ?_).trans he
  simp only [Prod.swap_prod_mk,hX]
  ring

theorem trace_of_similarity (X : HS) (hX : ∀ i j, X (i,j) = ⟪b i,D (b j)⟫_ℂ)
    (h : ∀ x, V (U x) = x) (h' : ∀ x, U (V x) = x)
    (hd : ∀ j, D (U (b j)) = d j • U (b j)) (hs : Summable (fun j => ‖d j‖ ^ 2)) :
    tracePair X X = ∑' j, d j ^ 2 := by
  rw [matrix_square b D X hX]
  refine (tsum_congr fun i => (mixed_sum_second b U V D h' hd i).symm).trans ?_
  rw [Summable.tsum_comm (f := fun j i => mixed b U V d (j,i)) (mixed_summable b U V hs)]
  exact tsum_congr (mixed_sum_first b U V h d)

end Polygon.Tail
