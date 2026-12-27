import Polygon.OrbitEscapeRegular
import Polygon.OrbitDensityRapid

/-! # Rapid decay for unresolved directions of full-plane phases -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Metric
open scoped Classical ContDiff

namespace Unfold
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Coherent.Moving
theorem rapid
    (hl : l ∈ sheets e (elapsed P S) X)
    (hL : (CornerPlan.plan _ _ _ hl).Located R)
    (hr : ∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts)
    (hm : ∃ i, (CornerPlan.plan _ _ _ hl).entering i ≠ (CornerPlan.plan _ _ _ hl).leaving i) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
      e = Y.A.edge ∘ w → ∀ {ℓ : ℝ}, w ∈ Y.surviving ℓ Z S → Y.Centered S w X d →
      ∀ m : Fin (S.degree+1) → Option (Fin n),
        (∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i) →
        (∀ i, diskChart 0 R (X i) (4*d) (m i)) →
      ∀ V : Y.SeriesBundle Z S w J, (∀ i hi, (V i hi).OpenTable) →
      ∀ {C D : Cutoff}, Away C → Away D → Mesh.InBand C D d →
      ∀ (x : space n) (k : ℕ) (q : ℝ), Rate q (mass F S w X J m V l C D x k) := by
  intro J
  filter_upwards [rapid_of_symbol hl hL hm,Mesh.rapid_symbol hl hL hr]
    with d h₁ h₂ Y Z F w he ℓ hw hx m ht hd V ho C D hc hd' hb x k q
  exact h₁ F w he m V C D x k (h₂ F w he hw hx m ht hd V ho hc hd' hb x k) q

end Unfold
end Polygon.Transfer.NormalForm.Sectors
