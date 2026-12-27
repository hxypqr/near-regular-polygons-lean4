import Polygon.OrbitGramPatch

/-! # Exact analytic phase reduction of an interior physical sheet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


theorem Mesh.physical_patch
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R)
    (hv : ¬(plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts)
    (hc : (plan _ _ _ hl).cuts.Nonempty)
    {u p : Samples S.degree} (hu : (plan _ _ _ hl).Spaced u) (hp : ∀ i, 0 < p i) :
    let A := plan _ _ _ hl
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    ∃ (b : Samples S.degree) (D : Longitudinal.Chart S.degree (CycleSpace S.degree)),
      (∀ i, b i ^ 2 = 1) ∧ A.Patch b u p (frame V A.entering H.unit) D ∧
      ∀ v ∈ D.U, Y.slotPhase S w V J l 0 (D.push v) = energy v := by
  intro A J
  obtain ⟨hf,b,hb,he⟩ := Mesh.physical_coordinates hl H hv hi
  obtain ⟨D,hd⟩ := hu.patch hc hb hp _ hf
  refine ⟨b,D,hb,hd,fun v hv => ?_⟩
  rw [Longitudinal.Chart.push,hd.frame_eq]
  exact (he (D.g v).1.1 (D.g v).1.2 (D.g v).2).trans (hd.exact_phase v hv)

end Polygon.Transfer.NormalForm.Sectors

