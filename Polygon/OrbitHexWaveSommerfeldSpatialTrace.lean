import Polygon.OrbitHexWaveSommerfeldTraceReplace

/-! The trace computed in an arbitrary fixed basis of the plane.
Absolute convergence follows from Parseval, before changing bases. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail ContinuousLinearMap
open scoped InnerProductSpace

variable {K : Body} {A : Operators (Mass K)} {d : ℕ → ℂ} {ι : Type}

lemma padded_diagonal (ha : ∀ i, A (basis K i) = d i • basis K i) (v : Ambient) :
    ⟪v,padded K A v⟫_ℂ = ∑' j, d j * (⟪mode K j,v⟫_ℂ * ⟪v,mode K j⟫_ℂ) := by
  let w := (closed K).orthogonalProjectionOnto v
  have hu := (basis K).tsum_inner_mul_inner (adjoint A w) w
  rw [padded_apply,← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← adjoint_inner_left,← hu]
  apply tsum_congr
  intro j
  rw [adjoint_inner_left,ha]
  erw [inner_smul_right w (basis K j) (d j)]
  unfold w
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,basis_apply]
  change d j * ⟪v,mode K j⟫_ℂ * ⟪mode K j,v⟫_ℂ = _
  rw [mul_assoc,mul_comm ⟪v,mode K j⟫_ℂ]

lemma reweighted (b : HilbertBasis ι ℂ Ambient) (hd : Summable (fun i => ‖d i‖)) :
    Summable (Function.uncurry (fun j i =>
      d j * (⟪mode K j,b i⟫_ℂ * ⟪b i,mode K j⟫_ℂ))) := by
  let f (p : ℕ × ι) := ‖d p.1‖ * ‖⟪b p.2,mode K p.1⟫_ℂ‖^2
  have hh (j : ℕ) : ∑' i, f (j,i) ≤ ‖d j‖ := by
    dsimp only [f]
    rw [tsum_mul_left]
    apply mul_le_of_le_one_right (norm_nonneg _)
    refine (b.orthonormal.tsum_inner_products_le (mode K j)).trans ?_
    rw [(ortho K).norm_eq_one,one_pow]
  have hp (p : ℕ × ι) : 0 ≤ f p := by unfold f; positivity
  have hf : Summable f := by
    refine (summable_prod_of_nonneg hp).mpr ⟨fun j => ?_,?_⟩
    · exact (b.orthonormal.inner_products_summable (mode K j)).mul_left ‖d j‖
    · exact Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun _ => hp _)) hh hd
  refine Summable.of_norm_bounded hf (fun p => ?_)
  dsimp only [Function.uncurry,f]
  rw [norm_mul,norm_mul,norm_inner_symm (𝕜:=ℂ) (mode K p.1),sq]

theorem spatial_sum (b : HilbertBasis ι ℂ Ambient)
    (ha : ∀ i, A (basis K i) = d i • basis K i)
    (hd : Summable (fun i => ‖d i‖)) :
    HasSum (fun i => ⟪b i,padded K A (b i)⟫_ℂ) (∑' j, d j) := by
  have hu := reweighted (K:=K) b hd
  simp_rw [padded_diagonal ha]
  have he : (∑' i, ∑' j, d j * (⟪mode K j,b i⟫_ℂ * ⟪b i,mode K j⟫_ℂ)) = ∑' j, d j := by
    rw [hu.tsum_comm]
    apply tsum_congr
    intro j
    rw [tsum_mul_left,b.tsum_inner_mul_inner,inner_self_eq_norm_sq_to_K,(ortho K).norm_eq_one]
    simp
  rw [← he]
  exact hu.prod_symm.prod.hasSum

end Polygon.Hexagon.Packet.Spectral.Window

