import Polygon.OrbitSpatialExactLinks
import Polygon.OrbitSpatialExactAction

/-! # Exact normal coordinates on an interior physical reflected sheet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

open Longitudinal

def developedAction (G : CornerPlan e T X) (b u p z : Samples k) :=
  ∑ i, p i * (G.developedGap (b i) (u (previous i)) (u i) (z (previous i)) (z i) i - T i)

theorem Located.frame_action (H : G.Located R) (ha : ∀ i, G.entering i = G.leaving i) :
    ∃ b : Samples k, (∀ i, b i ^ 2 = 1) ∧ ∀ u p z : Samples k,
      let v := frame X G.entering H.unit ((u,p),z)
      Beam.action (beams e T X) G.cutsᶜ 0 T G.image
        (v.1 ∘ previous) v.1 v.2 = G.developedAction b u p z := by
  choose b hb ht using H.frame_link
  refine ⟨b,hb,fun u p z => ?_⟩
  have he : G.outFrame u z = G.inFrame u z := by
    funext i
    simp only [outFrame,inFrame,ha]
  simp only [frame_apply]
  change Beam.action (beams e T X) G.cutsᶜ 0 T G.image
    (G.inFrame u z ∘ previous) (G.inFrame u z) p = _
  unfold Beam.action developedAction
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj := ht i u z
  rw [he] at hj
  rw [Function.comp_apply,hj]

end CornerPlan
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}

theorem Mesh.physical_coordinates
    (hl : l ∈ CornerPlan.sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (CornerPlan.plan _ _ _ hl).Located R)
    (hv : ¬(CornerPlan.plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts) :
    let A := CornerPlan.plan _ _ _ hl
    let g := frame V A.entering H.unit
    MeasureTheory.MeasurePreserving g ∧
    ∃ b : Samples S.degree, (∀ i, b i ^ 2 = 1) ∧ ∀ u p z : Samples S.degree,
      Y.slotPhase S w V (directSet (Y.A.edge ∘ w) (elapsed P S) V) l 0 (g ((u,p),z)) =
        A.developedAction b u p z := by
  intro A g
  refine ⟨frame_preserving _ _ _,?_⟩
  obtain ⟨b,hb,ht⟩ := H.frame_action (fun i => H.align hv (hi i))
  refine ⟨b,hb,fun u p z => ?_⟩
  have he : A.cutsᶜ = directSet (Y.A.edge ∘ w) (elapsed P S) V := compl_compl _
  unfold Mesh.slotPhase
  rw [← he]
  exact ht u p z

end Polygon.Transfer.NormalForm.Sectors
