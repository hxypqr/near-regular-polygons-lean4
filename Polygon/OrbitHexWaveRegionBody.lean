import Polygon.OrbitHexWaveRegionAverage
import Polygon.OrbitHexWaveRegionRows

/-! Heat identity on an arbitrary compact convex comparison body. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Weierstrass
open Real Filter Topology MeasureTheory Tail CornerRate.Kernel
open scoped InnerProductSpace

variable {K : Body} {a : ℝ}

theorem body_basis (D : Rows K) (ha : 0 < a) (i : ℕ) :
    ∀ᵐ x ∂volume, (average K ha (basis K i)).val x =
      ⟪row D a x,(basis K i).val⟫_ℂ := by
  rw [average_basis]
  filter_upwards [D.toFlow.coefficients,Lp.coeFn_smul (exp (-a*eigen K i):ℂ)
    (basis K i).val,basis_mass K i] with x hx hs hb
  change (basis K i).val x = _ at hb
  change (((exp (-a*eigen K i):ℂ) • (basis K i).val : Ambient) x) = _
  rw [hs,Pi.smul_apply,hb,row_inner,hx i a ha,Complex.ofReal_mul,smul_eq_mul]

lemma row_projection (D : Rows K) (a : ℝ) (x : Plane) (v : Ambient) :
    ⟪row D a x,((closed K).orthogonalProjectionOnto v).val⟫_ℂ =
      ⟪row D a x,v⟫_ℂ := by
  have he := (Submodule.sub_starProjection_mem_orthogonal (K:=closed K) v) _
    (lifted_mem K (D.row a x))
  rw [inner_sub_right,sub_eq_zero] at he
  exact he.symm

theorem body_kernel (K : Body) (ha : 0 < a) (v : Ambient) :
    ∀ᵐ x ∂volume, padded K (average K ha) v x =
      ∫ y, (killed K a x y:ℂ) * v y := by
  obtain ⟨d⟩ := evolution K
  let D := d.rows
  filter_upwards [extend_rows (average K ha) (row D a) (body_basis D ha)
    ((closed K).orthogonalProjectionOnto v)] with x hx
  rw [padded_apply,hx,row_projection,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_ae D ha x] with y hy
  rw [hy,RCLike.inner_apply,Complex.conj_ofReal,mul_comm]

end Polygon.Hexagon.Packet.Spectral.Weierstrass
