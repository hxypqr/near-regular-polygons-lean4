import Polygon.OrbitHexWaveSommerfeldMergeNorm

/-! A perturbation between two Hilbert-Schmidt blocks costs one
operator norm, with absolute convergence in every orthonormal basis. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer NormalForm.Cone ContinuousLinearMap
open scoped InnerProductSpace

variable {A B : Operators Ambient} {P Q : ℝ} {ι : Type}

private lemma half_bound (x y : ℝ) :
    x*y ≤ (2:ℝ)⁻¹ * (x^2 + y^2) := by nlinarith [sq_nonneg (x-y)]

private lemma sandwich_point {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B X : Operators E) (v : E) :
    ‖⟪v,(A * X * B) v⟫_ℂ‖ ≤
    ‖X‖ * ((2:ℝ)⁻¹ * (‖adjoint A v‖^2 + ‖B v‖^2)) := by
  change ‖⟪v,A (X (B v))⟫_ℂ‖ ≤ _
  rw [← adjoint_inner_left]
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (half_bound _ _) (norm_nonneg _)

lemma Square.sandwich (hA : Square A P) (hB : Square B Q) (X : Operators Ambient) :
    TraceBound (A * X * B) (‖X‖ * ((P+Q)/2)) := by
  intro ι b
  have h₁ := hA.right X
  refine ⟨?_,fun κ c => (h₁.exchange hB b b).trans (hB.exchange h₁ b c)⟩
  rw [div_eq_inv_mul]
  refine ((((hA.star ι b).add (hB ι b)).mul (by norm_num : 0 ≤ (2:ℝ)⁻¹)).mul
    (norm_nonneg X)).mono (fun _ => norm_nonneg _) (fun i => ?_)
  exact sandwich_point A B X (b i)

lemma Square.sandwich_sub (hA : Square A P) (hB : Square B Q)
    (b : HilbertBasis ι ℂ Ambient) (X Y : Operators Ambient) :
    spatialTrace b (A * X * B) - spatialTrace b (A * Y * B) =
      spatialTrace b (A * (X-Y) * B) := by
  rw [mul_sub,sub_mul]
  unfold spatialTrace
  rw [← (((hA.right X).product hB b).1.of_norm).tsum_sub
    ((hA.right Y).product hB b).1.of_norm]
  exact tsum_congr (fun i => (inner_sub_right _ _ _).symm)

lemma Square.sandwich_norm (hA : Square A P) (hB : Square B Q)
    (b : HilbertBasis ι ℂ Ambient) (X Y : Operators Ambient) :
    ‖spatialTrace b (A * X * B) - spatialTrace b (A * Y * B)‖ ≤ ‖X-Y‖ * ((P+Q)/2) := by
  rw [hA.sandwich_sub hB]
  exact (hA.sandwich hB _).norm_le b

lemma Square.front_norm (hA : Square A P) (hB : Square B Q)
    (b : HilbertBasis ι ℂ Ambient) (X Y : Operators Ambient) :
    ‖spatialTrace b (X * A * B) - spatialTrace b (Y * A * B)‖ ≤ ‖X-Y‖ * ((P+Q)/2) := by
  rw [(hA.left X).exchange hB b b,(hA.left Y).exchange hB b b,← mul_assoc,← mul_assoc,
    add_comm P]
  exact hB.sandwich_norm hA b X Y

lemma Square.back_norm (hA : Square A P) (hB : Square B Q)
    (b : HilbertBasis ι ℂ Ambient) (X Y : Operators Ambient) :
    ‖spatialTrace b (A * B * X) - spatialTrace b (A * B * Y)‖ ≤ ‖X-Y‖ * ((P+Q)/2) := by
  rw [mul_assoc,mul_assoc,hA.exchange (hB.right X) b b,hA.exchange (hB.right Y) b b,add_comm P]
  exact hB.sandwich_norm hA b X Y

variable {C D E : Cutoff} {W V Z : Slab} {t s : ℝ}

theorem Merge.trace (H : Merge D C E) (hd : Away D) (hc : Away C) (he : Away E)
    (hw : W.Captures t) (hv : V.Captures s) (hz : Z.Captures (t+s)) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h →
      ∀ {A B : Operators Ambient} {P Q : ℝ}, Square A (P/h^2) → Square B (Q/h^2) →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
      ‖spatialTrace b (A * (padded K (smooth K W hd h t) * padded K (smooth K V hc h s)) * B) -
       spatialTrace b (A * padded K (smooth K Z he h (t+s)) * B)‖ ≤
         (M * ((P+Q)/2))*h^q := by
  obtain ⟨M,hM,hm⟩ := H.combine hd hc he hw hv hz (q+2)
  refine ⟨M,hM,fun K h hh A B P Q hA hB ι b => ?_⟩
  have hP := (tsum_nonneg (fun i => sq_nonneg ‖A (b i)‖)).trans (hA ι b).2
  have hQ := (tsum_nonneg (fun i => sq_nonneg ‖B (b i)‖)).trans (hB ι b).2
  refine (hA.sandwich_norm hB b _ _).trans
    ((mul_le_mul_of_nonneg_right (hm K h hh) (div_nonneg (add_nonneg hP hQ)
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  rw [pow_add]
  apply le_of_eq
  field_simp

end Polygon.Hexagon.Packet.Spectral.Window

