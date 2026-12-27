import Polygon.OrbitSpatialExactPositive

/-! # The unique transverse minimum of each interior stationary sheet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

end CornerPlan
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}

theorem Mesh.slotPhase_minimum
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R)
    (hv : ¬(plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts)
    (hc : (plan _ _ _ hl).cuts.Nonempty) :
    let A := plan _ _ _ hl
    let g := frame V A.entering H.unit
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    ∀ᶠ u : Samples S.degree in 𝓝 0, ∀ p : Samples S.degree, (∀ i, 0 < p i) →
      ∀ z : Samples S.degree,
      let F := Y.slotPhase S w V J l 0 (g ((u,p),z))
      Longitudinal.pair u p ≤ F ∧ (F = Longitudinal.pair u p ↔ z = 0) := by
  intro A g J
  obtain ⟨_,b,hb,he⟩ := Mesh.physical_coordinates hl H hv hi
  filter_upwards [Mesh.slotPhase_longitudinal hl H hv hi] with u hu p hp z
  dsimp only
  refine ⟨?_,?_⟩
  · exact (A.developed_bound hb hp u z).trans_eq (he u p z).symm
  constructor
  · intro hz
    by_contra hn
    exact (A.developed_strict hc hb hp u hn).ne ((he u p z).symm.trans hz).symm
  intro hz
  rw [hz,Longitudinal.paired]
  have heq : g ((u,p),0) = (A.arriveAt u,p) := by
    simp only [g,frame_apply,Pi.zero_apply,zero_smul,add_zero]
    rfl
  rw [heq]
  exact hu p

end Polygon.Transfer.NormalForm.Sectors
