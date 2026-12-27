import Polygon.OrbitSpatialWaveDuhamel
import Polygon.OrbitHexWaveDensity
import Polygon.BridgeGroundLipschitz
import Polygon.CapacityHelmBoundaryTest

/-! # Green's identity for full-plane trial packets at a polygon boundary

Only the trial displacement needs zero trace. Its spatial Laplacian is
computed before restriction, so no boundary distribution is inserted. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology MeasureTheory Tail CornerRate.Kernel
open scoped InnerProductSpace
variable {K : Body}

def restrictWave (K : Body) := (closed K).orthogonalProjectionOnto

lemma restrict_coeff (K : Body) (i : ℕ) (f : Ambient) :
    coeff K i (restrictWave K f) = ⟪mode K i,f⟫_ℂ := by
  rw [coeff,restrictWave,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,basis_apply]
  rfl

lemma real_coeff (K : Body) (i : ℕ) (f : Ambient) (r : ℂ →L[ℝ] ℝ) :
    r (coeff K i (restrictWave K f)) = ∫ x, (modePair K i).1 x * r (f x) := by
  rw [restrict_coeff,L2.inner_def,← r.integral_comp_comm (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [mode_ae K i] with x hx
  rw [hx,modePair_scalar,RCLike.inner_apply]
  simp only [Complex.conj_ofReal]
  rw [mul_comm,← Complex.real_smul,map_smul,smul_eq_mul]

lemma real_lap (K : Body) (i : ℕ) (f d : Ambient) (r : ℂ →L[ℝ] ℝ)
    {u : Plane → ℝ} (hu : Trials.Smooth u) (hb : ∀ x ∈ frontier K.pts, u x = 0)
    (hf : ∀ᵐ x ∂volume, r (f x) = u x)
    (hd : ∀ᵐ x ∂volume, r (d x) = Strict.lap u x) :
    r (coeff K i (restrictWave K d)) = -eigen K i * r (coeff K i (restrictWave K f)) := by
  rw [real_coeff,real_coeff]
  have h₁ := Strict.Helm.boundary_test (modePair_H0 K i) (modePair_all K i) hu hb
  refine Eq.trans (integral_congr_ae ?_) (h₁.trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [hd] with x hx
    rw [hx]
  · filter_upwards [hf] with x hx
    rw [hx]

end Polygon.Hexagon.Packet.Spectral.Evolution
