import Polygon.OrbitWordParamConeJetSingle
import Polygon.OrbitRouteWallPairing

/-! # Extending uncut symbol estimates to the true wall and its reflection -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open Real Set Filter Topology Metric MeasureTheory
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {f g : Plane → ℂ} {d : ℕ} {M : ℝ} {U V : Set Plane} {K : Body}


theorem SymbolAt.closed_side (hf : SymbolAt f d M (U ∩ interior K.pts))
    (hv : IsOpen V) (hvu : V ⊆ U)
    (he : EqOn g f (interior K.pts))
    (hs : ∀ x ∈ V ∩ K.pts, ContDiffAt ℝ ∞ g x) :
    SymbolAt g d M (V ∩ K.pts) := by
  intro x hx
  refine ⟨hs x hx,fun j hj => ?_⟩
  haveI : NeBot (𝓝[interior K.pts] x) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact subset_closure hx.2
  have hl : Tendsto (fun y => ‖iteratedFDeriv ℝ j g y‖) (𝓝[interior K.pts] x)
      (𝓝 ‖iteratedFDeriv ℝ j g x‖) :=
    ((hs x hx).continuousAt_iteratedFDeriv (k:=j)
      (WithTop.coe_le_coe.mpr le_top)).norm.continuousWithinAt
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hx.1)]
    with y hy hy'
  have he' : g =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_interior.mem_nhds hy] with v h using he h
  rw [(he'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact (hf y ⟨hvu hy',hy⟩).2 j hj

lemma isometry_jet (e : Plane ≃ᵢ Plane) (f : Plane → ℂ) (x : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (f ∘ e) x‖ = ‖iteratedFDeriv ℝ k f (e x)‖ := by
  let L := e.toRealLinearIsometryEquiv
  let g := fun v => f (v+e 0)
  have he : f ∘ e = g ∘ L := by
    funext y
    simp [g,L,IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [he,L.norm_iteratedFDeriv_comp_right]
  unfold g
  rw [iteratedFDeriv_comp_add_right]
  simp [L,IsometryEquiv.toRealLinearIsometryEquiv_apply]

theorem SymbolAt.odd (hf : SymbolAt f d M U)
    (e : Plane ≃ᵢ Plane) (ho : ∀ x, f (e x) = -f x) :
    SymbolAt f d M (U ∪ e ⁻¹' U) := by
  rintro x (hx|hx)
  · exact hf x hx
  obtain ⟨hs,hb⟩ := hf (e x) hx
  have hc : ContDiff ℝ ∞ e :=
    e.toRealAffineIsometryEquiv.toContinuousAffineEquiv.toContinuousAffineMap.contDiff
  have he : f = -(f ∘ e) := by
    funext x
    simp only [Pi.neg_apply,Function.comp_apply,ho,neg_neg]
  have h' : ContDiffAt ℝ ∞ (f ∘ e) x := hs.comp x hc.contDiffAt
  rw [he]
  refine ⟨h'.neg,fun k hk => ?_⟩
  rw [iteratedFDeriv_neg_apply,norm_neg,isometry_jet]
  exact hb k hk

end Polygon.Transfer.NormalForm.Sectors.Coherent
