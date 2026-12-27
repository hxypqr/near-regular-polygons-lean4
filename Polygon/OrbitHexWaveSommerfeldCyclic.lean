import Polygon.OrbitHexWaveSommerfeldSquare

/-! Absolute convergence and cyclic exchange of two Hilbert-Schmidt
blocks, allowing different spatial bases at the two ends. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail ContinuousLinearMap
open scoped InnerProductSpace

variable {A B : Operators Ambient} {M N : ℝ} {ι κ : Type}

private lemma cross (x y : ℝ) : x*y ≤ (2:ℝ)⁻¹*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

private lemma entry_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : Operators E) (x y : E) :
    ‖⟪x,A y⟫_ℂ * ⟪y,B x⟫_ℂ‖ ≤ ‖⟪y,adjoint A x⟫_ℂ‖^2 + ‖⟪y,B x⟫_ℂ‖^2 := by
  rw [norm_mul,adjoint_inner_right,norm_inner_symm (A y) x]
  exact (cross _ _).trans (mul_le_of_le_one_left (by positivity) (by norm_num))

theorem Square.product (H : Square A M) (G : Square B N)
    (b : HilbertBasis ι ℂ Ambient) :
    Budget ((M+N)/2) (fun i => ‖⟪b i,(A*B) (b i)⟫_ℂ‖) := by
  rw [div_eq_inv_mul]
  refine (((H.star ι b).add (G ι b)).mul (by norm_num : 0 ≤ (2:ℝ)⁻¹)).mono
    (fun _ => norm_nonneg _) (fun i => ?_)
  change ‖⟪b i,A (B (b i))⟫_ℂ‖ ≤ _
  rw [← adjoint_inner_left]
  exact (norm_inner_le_norm _ _).trans (cross _ _)

theorem Square.trace_bound (H : Square A M) (G : Square B N)
    (b : HilbertBasis ι ℂ Ambient) :
    ‖spatialTrace b (A*B)‖ ≤ (M+N)/2 :=
  (norm_tsum_le_tsum_norm (H.product G b).1).trans (H.product G b).2

theorem Square.exchange (H : Square A M) (G : Square B N)
    (b : HilbertBasis ι ℂ Ambient) (c : HilbertBasis κ ℂ Ambient) :
    spatialTrace b (A*B) = spatialTrace c (B*A) := by
  let f (i : ι) (j : κ) := ⟪b i,A (c j)⟫_ℂ * ⟪c j,B (b i)⟫_ℂ
  have he (T : Operators Ambient) (R : ℝ) (h : Square T R) :
      Summable (fun p : ι × κ => ‖⟪c p.2,T (b p.1)⟫_ℂ‖^2) := by
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => ?_,?_⟩
    · exact c.orthonormal.inner_products_summable (T (b i))
    · simp only [parseval]
      exact (h ι b).1
  have hs : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded ((he _ _ H.star).add (he _ _ G)) ?_
    exact fun p => entry_bound A B (b p.1) (c p.2)
  have hb (i : ι) : ∑' j, f i j = ⟪b i,(A*B) (b i)⟫_ℂ := by
    have h := c.tsum_inner_mul_inner (adjoint A (b i)) (B (b i))
    simp only [adjoint_inner_left] at h
    exact h
  have hc (j : κ) : ∑' i, f i j = ⟪c j,(B*A) (c j)⟫_ℂ := by
    have h := b.tsum_inner_mul_inner (adjoint B (c j)) (A (c j))
    simp only [adjoint_inner_left] at h
    exact (tsum_congr fun i => mul_comm ⟪b i,A (c j)⟫_ℂ ⟪c j,B (b i)⟫_ℂ).trans h
  exact (tsum_congr hb).symm.trans (hs.tsum_comm.symm.trans (tsum_congr hc))

end Polygon.Hexagon.Packet.Spectral.Window

