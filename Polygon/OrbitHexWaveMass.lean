import Polygon.OrbitHexWaveStrip
import Polygon.TailPhysicalSpace
import Polygon.TailDiagonalUnit

/-! The complex mass space of the Dirichlet modes of an actual body.
It is realized as the closed span in L² of the plane of the complex
extensions of the normalized physical eigenfunctions. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Tail MeasureTheory Submodule
open scoped InnerProductSpace

abbrev Ambient := Lp ℂ 2 (volume : Measure Plane)

def mode (K : Body) (i : ℕ) : Ambient :=
  Complex.ofRealCLM.compLp (Tail.Physical.e K i)

lemma mode_ae (K : Body) (i : ℕ) :
    ∀ᵐ x ∂(volume : Measure Plane), mode K i x = ↑(Tail.Physical.e K i x) :=
  Complex.ofRealCLM.coeFn_compLp _

lemma ortho (K : Body) : Orthonormal ℂ (mode K) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have he : ⟪mode K i,mode K j⟫_ℂ =
      ↑(⟪Tail.Physical.e K i,Tail.Physical.e K j⟫_ℝ) := by
    rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [mode_ae K i,mode_ae K j] with x hi hj
    rw [hi,hj]
    simp [RCLike.inner_apply]
  rw [he,orthonormal_iff_ite.mp (Tail.Physical.on_mass K)]
  split <;> simp

def closed (K : Body) : Submodule ℂ Ambient :=
  (span ℂ (Set.range (mode K))).topologicalClosure

abbrev Mass (K : Body) := ↥(closed K)

instance (K : Body) : CompleteSpace (Mass K) :=
  (span ℂ (Set.range (mode K))).isClosed_topologicalClosure.completeSpace_coe

lemma mem (K : Body) (i : ℕ) : mode K i ∈ closed K :=
  (le_topologicalClosure _) (subset_span (Set.mem_range_self i))

def unit (K : Body) : ℕ → Mass K := Set.codRestrict (mode K) (closed K) (mem K)

lemma unit_ortho (K : Body) : Orthonormal ℂ (unit K) :=
  (ortho K).codRestrict _ (mem K)

lemma total (K : Body) : (span ℂ (Set.range (unit K)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hv : span ℂ (Set.range (mode K)) ≤ (ℂ ∙ (x:Ambient))ᗮ := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr
      (hx _ (subset_span (Set.mem_range_self i)))
  have hw : closed K ≤ (ℂ ∙ (x:Ambient))ᗮ :=
    topologicalClosure_minimal _ hv (isClosed_orthogonal _)
  have hz : ⟪(x:Ambient),(x:Ambient)⟫_ℂ = 0 :=
    mem_orthogonal_singleton_iff_inner_left.mp (hw x.property)
  exact show x = 0 from Subtype.ext (inner_self_eq_zero.mp hz)

def basis (K : Body) : HilbertBasis ℕ ℂ (Mass K) :=
  HilbertBasis.mkOfOrthogonalEqBot (unit_ortho K) (total K)

lemma basis_apply (K : Body) (i : ℕ) : basis K i = unit K i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

def includeMass (K : Body) : Mass K →ₗᵢ[ℂ] Ambient := (closed K).subtypeₗᵢ

lemma basis_mass (K : Body) (i : ℕ) :
    ∀ᵐ x ∂(volume : Measure Plane), includeMass K (basis K i) x = ↑(Tail.Physical.e K i x) := by
  rw [basis_apply]
  exact mode_ae _ _

end Polygon.Hexagon.Packet.Spectral
