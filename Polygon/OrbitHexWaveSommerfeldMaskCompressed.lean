import Polygon.OrbitHexWaveSommerfeldMaskAdjoint
import Polygon.OrbitHexWaveSommerfeldSeparated

/-! Both variables of a padded kernel may be restricted to the true
interior. This also gives the adjoint action with the same convention. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k : SpatialKernel} {K : Body} {A : Operators Ambient}

def inputInterior (K : Body) (k : SpatialKernel) : SpatialKernel :=
  fun x => (interior K.pts).indicator (k x)

theorem Controlled.interior_input (hk : Controlled k) (K : Body) :
    Controlled (inputInterior K k) := by
  obtain ⟨hm,g,h,hg,hh,hb⟩ := hk
  refine ⟨?_,g,h,hg,hh,fun x y => ?_⟩
  · have he : Function.uncurry (inputInterior K k) =
        (Prod.snd ⁻¹' interior K.pts).indicator (Function.uncurry k) := by
      ext1 v
      by_cases hy : v.2 ∈ interior K.pts <;> simp [inputInterior,Function.uncurry,hy]
    rw [he]
    exact hm.indicator (isOpen_interior.measurableSet.preimage measurable_snd)
  exact (norm_indicator_le_norm_self _ _).trans (hb x y)

theorem Acts.interior_input (hA : Acts k A) (hp : ∃ T, A = padded K T) :
    Acts (inputInterior K k) A := by
  obtain ⟨T,rfl⟩ := hp
  intro v
  let w := (closed K).orthogonalProjectionOnto v
  have he : padded K T v = padded K T w.val := by
    rw [padded_apply,padded_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [he]
  filter_upwards [hA w.val] with x hx
  rw [hx]
  apply integral_congr_ae
  filter_upwards [projected_ae K v] with y hy
  change _ * ((closed K).orthogonalProjectionOnto v).val y = _
  rw [hy]
  by_cases hm : y ∈ interior K.pts <;> simp [inputInterior,hm]

theorem Acts.interior_adjoint (hA : Acts k A) (hk : Controlled k)
    (hp : ∃ T, A = padded K T) :
    Acts (mirror (inputInterior K k)) (adjoint A) :=
  (hA.interior_input hp).adjoint_kernel (hk.interior_input K)

end Polygon.Hexagon.Packet.Spectral.Window

