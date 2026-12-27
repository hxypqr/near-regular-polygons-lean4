import Polygon.OrbitHexWaveRegionPull
import Polygon.OrbitHexWaveSommerfeldMovingRapid

/-! Rigid transport rotates the Schwartz envelope without changing any radial jet seminorm. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


def rotate (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    e.toRealLinearIsometryEquiv.toContinuousLinearEquiv g

lemma rotate_apply (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane, ℂ)) (u : Plane) :
    rotate e g u = g (e.toRealLinearIsometryEquiv u) := rfl

lemma rotate_jets (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane, ℂ)) (u : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (rotate e g) u‖ =
    ‖iteratedFDeriv ℝ k g (e.toRealLinearIsometryEquiv u)‖ :=
  e.toRealLinearIsometryEquiv.norm_iteratedFDeriv_comp_right g u k

lemma rotate_seminorm (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane, ℂ)) (l k : ℕ) :
    SchwartzMap.seminorm ℝ l k (rotate e g) ≤ SchwartzMap.seminorm ℝ l k g := by
  apply SchwartzMap.seminorm_le_bound ℝ l k _ (apply_nonneg _ _)
  intro u
  rw [rotate_jets]
  simpa only [LinearIsometryEquiv.norm_map] using
    (SchwartzMap.le_seminorm ℝ l k g (e.toRealLinearIsometryEquiv u))

def offset (e : Plane ≃ᵢ Plane) (h : ℝ) (ξ : Plane) :=
  phase (2*π*⟪e 0,carrier h ξ⟫_ℝ)

lemma state_iso (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane, ℂ)) (h : ℝ)
    (x y ξ u z : Plane) (hx : e y = x) (hξ : e.toRealLinearIsometryEquiv u = ξ) :
    state g h x ξ (e z) = offset e h ξ * state (rotate e g) h y u z := by
  have hp : ⟪e z,carrier h ξ⟫_ℝ =
      ⟪e 0,carrier h ξ⟫_ℝ + ⟪z,carrier h u⟫_ℝ := by
    have hu : e.toRealLinearIsometryEquiv (carrier h u) = carrier h ξ := by
      rw [carrier,carrier,map_smul,hξ]
    have he := e.toRealLinearIsometryEquiv.inner_map_map z (carrier h u)
    rw [hu,IsometryEquiv.toRealLinearIsometryEquiv_apply,inner_sub_left] at he
    linarith
  have he : e.toRealLinearIsometryEquiv ((√h)⁻¹ • (z-y)) = (√h)⁻¹ • (e z-x) := by
    rw [map_smul,map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply,hx,sub_sub_sub_cancel_right]
  rw [state,state,hp,mul_add,phase_add,rotate_apply,he,offset]
  ring

theorem packet_iso (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane, ℂ)) (hh : 0 < h)
    (x y ξ u : Plane) (hx : e y = x) (hξ : e.toRealLinearIsometryEquiv u = ξ) :
    Region.pull e (packet g hh x ξ) = offset e h ξ • packet (rotate e g) hh y u := by
  apply Lp.ext
  filter_upwards [Region.pull_ae e (packet g hh x ξ),
    (Region.preserving e).quasiMeasurePreserving.ae (packet_ae g hh x ξ),
    Lp.coeFn_smul (offset e h ξ) (packet (rotate e g) hh y u),
    packet_ae (rotate e g) hh y u] with z hz hg hs hu
  rw [hz,hg,hs,Pi.smul_apply,hu,smul_eq_mul]
  exact state_iso e g h x y ξ u z hx hξ

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

