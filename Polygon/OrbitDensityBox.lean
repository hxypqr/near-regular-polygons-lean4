import Polygon.OrbitDensityFixed
import Polygon.OrbitDensityFree

/-! # Uniform neighborhoods before specializing a mesh direction -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh.Center
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
variable (c : Y.Center)


def boxFor (x : space N) : c.Box :=
  let H := c.join.stationary_all c.located hn c.corner c.pos
  let I := H.choose_spec.choose_spec.2.2
  let T := I.choose_spec
  ⟨H.choose,H.choose_spec.choose,H.choose_spec.choose_spec.1,H.choose_spec.choose_spec.2.1,
   (T.2.2.2 x).choose,(T.2.2.2 x).choose_spec.1,I.choose,T.1,T.2.1,T.2.2.1⟩

theorem boxFor_valid (x : space N) : c.Valid (c.boxFor x) x := by
  intro a ha
  have H := c.join.stationary_all c.located hn c.corner c.pos
  obtain ⟨M,hM⟩ := (H.choose_spec.choose_spec.2.2.choose_spec.2.2.2 x).choose_spec.2 a ha.1 ha.2
  refine ⟨M,?_⟩
  filter_upwards [hM] with h hh s hs
  simpa only [mass,lead,mainTerm,smul_smul,mul_comm (Longitudinal.base _),boxFor] using hh s hs

theorem boxFor_same (x y : space N) : (c.boxFor x).K = (c.boxFor y).K := rfl

theorem frame_inv : Continuous c.F.symm := by
  let L := fun i => ((Longitudinal.axes (c.A.entering i) (c.located.unit i)).toLinearIsometryEquiv rfl).symm
  let g := fun v : CycleSpace c.S.degree =>
    (((fun i => L i (v.1 i - c.V i) 0), v.2), fun i => L i (v.1 i - c.V i) 1)
  have ht : Continuous g := by
    unfold g
    fun_prop
  suffices g = c.F.symm by rwa [←this]
  funext v
  apply c.F.injective
  rw [MeasurableEquiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  funext i
  change c.V i + (L i).symm (L i (v.1 i - c.V i)) = v.1 i
  rw [LinearIsometryEquiv.symm_apply_apply,add_sub_cancel]

lemma origin : c.F ((0,c.p),0) = (c.V,c.p) := by
  simp [Center.F,Longitudinal.frame_apply]

lemma box_near (U : c.Box) :
    ∀ᶠ v in 𝓝 (c.V,c.p), c.F.symm v ∈ U.K ∧ c.A.Spaced (c.F.symm v).1.1 := by
  have ht := c.frame_inv.tendsto (c.V,c.p)
  rw [← c.origin,MeasurableEquiv.symm_apply_apply] at ht
  rw [c.origin] at ht
  exact (ht.eventually (show ∀ᶠ q in 𝓝 ((0,c.p),0), q ∈ U.K from U.near)).and
    (ht.eventually ((continuous_fst.fst.tendsto _).eventually c.located.spaced.near))

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
