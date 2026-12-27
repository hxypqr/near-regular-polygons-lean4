import Polygon.OrbitSpatialWaveMirror

/-! # Bilinear symmetry of padded spectral windows -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open MeasureTheory Tail ContinuousLinearMap
open scoped InnerProductSpace

variable {K : Body} {A : Operators (Mass K)} {d : ℕ → ℂ}

lemma padded_mixed (ha : ∀ i, A (basis K i) = d i • basis K i) (v w : Ambient) :
    ⟪v,padded K A w⟫_ℂ = ∑' j, d j * (⟪mode K j,w⟫_ℂ * ⟪v,mode K j⟫_ℂ) := by
  let P := (closed K).orthogonalProjectionOnto
  have hu := (basis K).tsum_inner_mul_inner (adjoint A (P v)) (P w)
  rw [padded_apply,← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← adjoint_inner_left,← hu]
  apply tsum_congr
  intro j
  rw [adjoint_inner_left,ha]
  erw [inner_smul_right (P v) (basis K j) (d j)]
  unfold P
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,basis_apply]
  change d j * ⟪v,mode K j⟫_ℂ * ⟪mode K j,w⟫_ℂ = _
  rw [mul_assoc,mul_comm ⟪v,mode K j⟫_ℂ]

lemma padded_symm (ha : ∀ i, A (basis K i) = d i • basis K i) (v w : Ambient) :
    ⟪mirrorWave v,padded K A w⟫_ℂ = ⟪mirrorWave w,padded K A v⟫_ℂ := by
  rw [padded_mixed ha,padded_mixed ha]
  apply tsum_congr
  intro j
  rw [mirror_inner v,mirror_inner w,mirror_mode,mul_comm ⟪mode K j,w⟫_ℂ]

lemma padded_reverse (ha : ∀ i, A (basis K i) = d i • basis K i) (v : Ambient) :
    adjoint (padded K A) v = mirrorWave (padded K A (mirrorWave v)) := by
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,mirror_inner (padded K A (mirrorWave v)),padded_symm ha,mirror_twice]

end Polygon.Hexagon.Packet.Spectral.Evolution
