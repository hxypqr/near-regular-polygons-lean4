import Polygon.OrbitEscapeClockSum

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Change
open CutOrder
variable (A : Change Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m U)
    (W : Walls Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) X l)
    (K : Mesh.Seed P S (Y.A.edge ∘ w) X (A.label l))

include A I K in
lemma factors_eq : (∏ i, K.G.factors i) = ∏ i, I.G.factors i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,Complex.ofReal_prod]
  conv_rhs => rw [← one_mul (∏ i, _),← squared U,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I.G.cuts
  · rw [K.G.angle_value hj,I.G.angle_value hj,A.unit j (Finset.mem_compl.mp hj),one_mul]
  rw [K.G.direct_sign hj,I.G.direct_sign hj]
  exact A.sign j (l j)

variable {r : ℕ} [NeZero r]

include A I K in
theorem flux_eq (ho : I.G.cuts.card = r) :
    flux (C:=K.G) ho (K.joined.arm ho) = flux (C:=I.G) ho (I.joined.arm ho) := by
  rw [← K.joined.signed_flux ho,← I.joined.signed_flux ho,A.factors_eq I K]
  rfl

end Change

end Polygon.Transfer.NormalForm.Sectors.Unfold
