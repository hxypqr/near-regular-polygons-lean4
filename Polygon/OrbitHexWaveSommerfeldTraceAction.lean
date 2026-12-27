import Polygon.OrbitHexWaveSommerfeldMergeTrace

/-! Matrix entries and traces of an absolutely summable diagonal
operator between arbitrary bounded operators on the plane. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail ContinuousLinearMap
open scoped InnerProductSpace

variable {K : Body} {T : Operators (Mass K)} {d : ℕ → ℂ} {ι : Type}

lemma padded_cross (ha : ∀ i, T (basis K i) = d i • basis K i) (u v : Ambient) :
    ⟪u,padded K T v⟫_ℂ = ∑' j, d j * (⟪mode K j,v⟫_ℂ * ⟪u,mode K j⟫_ℂ) := by
  let w := (closed K).orthogonalProjectionOnto u
  let z := (closed K).orthogonalProjectionOnto v
  have hu := (basis K).tsum_inner_mul_inner (adjoint T w) z
  rw [padded_apply,← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← adjoint_inner_left,← hu]
  apply tsum_congr
  intro j
  rw [adjoint_inner_left,ha]
  erw [inner_smul_right w (basis K j) (d j)]
  unfold w z
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,basis_apply]
  change d j * ⟪u,mode K j⟫_ℂ * ⟪mode K j,v⟫_ℂ = _
  rw [mul_assoc,mul_comm ⟪u,mode K j⟫_ℂ]

lemma action_entry (ha : ∀ i, T (basis K i) = d i • basis K i)
    (A B : Operators Ambient) (u : Ambient) :
    ⟪u,(A * padded K T * B) u⟫_ℂ =
      ∑' j, d j * (⟪adjoint B (mode K j),u⟫_ℂ * ⟪u,A (mode K j)⟫_ℂ) := by
  change ⟪u,A (padded K T (B u))⟫_ℂ = _
  rw [← adjoint_inner_left,padded_cross ha]
  simp_rw [adjoint_inner_left]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) {P Q : ℝ}

private lemma weighted_summable (hd : Summable (fun i => ‖d i‖))
    (x : ℕ → E) (hx : ∀ j, ‖x j‖ ≤ P) :
    Summable (fun p : ℕ × ι => ‖d p.1‖ * ‖⟪b p.2,x p.1⟫_ℂ‖^2) := by
  refine (summable_prod_of_nonneg (fun p : ℕ × ι => mul_nonneg
    (norm_nonneg (d p.1)) (sq_nonneg ‖⟪b p.2,x p.1⟫_ℂ‖))).mpr ⟨fun j => ?_,?_⟩
  · exact (b.orthonormal.inner_products_summable (x j)).mul_left ‖d j‖
  · refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i => by positivity)
      (fun j => ?_) (hd.mul_right (P^2))
    dsimp only
    rw [tsum_mul_left,parseval]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx j) 2) (norm_nonneg _)

private lemma action_summable (hd : Summable (fun i => ‖d i‖))
    (x y : ℕ → E) (hx : ∀ j, ‖x j‖ ≤ P) (hy : ∀ j, ‖y j‖ ≤ Q) :
    Summable (Function.uncurry (fun j i => d j * (⟪x j,b i⟫_ℂ * ⟪b i,y j⟫_ℂ))) := by
  refine Summable.of_norm_bounded ((weighted_summable b hd x hx).add
    (weighted_summable b hd y hy)) (fun p => ?_)
  simp only [Function.uncurry,norm_mul,norm_inner_symm (𝕜:=ℂ) (x p.1)]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (show ‖⟪b p.2,x p.1⟫_ℂ‖ * ‖⟪b p.2,y p.1⟫_ℂ‖ ≤
      ‖⟪b p.2,x p.1⟫_ℂ‖^2 + ‖⟪b p.2,y p.1⟫_ℂ‖^2 by
       nlinarith [sq_nonneg (‖⟪b p.2,x p.1⟫_ℂ‖ - ‖⟪b p.2,y p.1⟫_ℂ‖)])
    (norm_nonneg _)

end

lemma action_sum (b : HilbertBasis ι ℂ Ambient) (A B : Operators Ambient)
    (ha : ∀ i, T (basis K i) = d i • basis K i) (hd : Summable (fun i => ‖d i‖)) :
    HasSum (fun i => ⟪b i,(A * padded K T * B) (b i)⟫_ℂ)
      (∑' j, d j * ⟪adjoint B (mode K j),A (mode K j)⟫_ℂ) := by
  have hn (X : Operators Ambient) (j) : ‖X (mode K j)‖ ≤ ‖X‖ :=
    (X.le_opNorm _).trans (by rw [(ortho K).norm_eq_one,mul_one])
  have hs := action_summable b hd _ _ (hn (adjoint B)) (hn A)
  simp_rw [action_entry ha]
  have he := hs.tsum_comm
  simp_rw [tsum_mul_left,b.tsum_inner_mul_inner] at he
  rw [← he]
  exact hs.prod_symm.prod.hasSum

end Polygon.Hexagon.Packet.Spectral.Window

