import Polygon.OrbitDensityBridge
import Polygon.OrbitUnfoldAmounts

/-! # An exact folded stationary piece, uniformly on every sufficiently fine mesh -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Metric Coherent.Moving
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image}

namespace Seed
variable (I : Seed P S e X l)

set_option maxHeartbeats 1300000 in
theorem symbols :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S)
      (hw : e = Y.A.edge ∘ w) {ℓ : ℝ}, w ∈ Y.surviving ℓ Z S → Y.Centered S w X δ →
      ∀ m : Fin (S.degree+1) → Option (Fin N),
        (∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i) →
        (∀ i, diskChart 0 R (X i) (4*δ) (m i)) →
      ∀ V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X),
        (∀ i hi, (V i hi).OpenTable) →
      ∀ {C D : Cutoff}, Away C → Away D → Mesh.InBand C D δ →
        I.Realized F hw.symm m (Unfold.weight m) V C D := by
  filter_upwards [I.uniform,self_mem_nhdsWithin] with δ hu (hd : 0 < δ)
    Y Z F w hw ℓ hw' hx m hm ht V ho C D hc hd' hb
  exact I.realize F hw.symm m _ V C D hd (by linarith : 2*δ < 4*δ)
    ((I.atWord hw.symm).centered_disks hx hw') hm ht (hu _ _ hw.symm 0) ho hc hd' hb

variable {I : Seed P S e X l} {F : Mobile Y Z} {hw : Y.A.edge ∘ w = e}
    {m : Fin (S.degree+1) → Option (Fin N)}
    {V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)}

set_option maxHeartbeats 1300000 in
theorem Realized.mass (A : I.Realized F hw m (Unfold.weight m) V C D) :
    let c := I.atWord hw
    ∃ (W : Y.SeriesBundle Z c.S c.w c.J) (b : c.Field → ℝ),
      (∀ x, c.Subordinate (c.boxFor x) W C D (c.wallGate F m (Unfold.weight m)) b) ∧
      HasCompactSupport b ∧
      ∀ x : space N, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ k,
        c.mass x (c.sectionSymbol x W C D k (c.wallGate F m (Unfold.weight m)) b) h s =
          Unfold.mass F S w X (directSet e (elapsed P S) X) m V l C D x k h s := by
  obtain ⟨W,b,hs,hb,he⟩ := A
  refine ⟨W,b,hs,hb,fun x => ?_⟩
  filter_upwards [he x] with h hh s hs' k
  unfold Center.mass Unfold.mass
  rw [I.direct hw,funext (I.action hw (h • s • x)),funext (hh s hs' k)]
  rfl

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
