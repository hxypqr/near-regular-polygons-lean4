import Polygon.OrbitEscapeClockIndex
import Polygon.OrbitUnfoldPool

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

namespace Clock
open Stage CutOrder
variable {r k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {ℓ η : ℝ} {δ : Accuracy Q} {G : Tuned B Q ℓ η}
    {S₁ : Window.Schedule (Q.n+1)} {w₁ : G.Y.SlotWord S₁}
    {p : Spot G.Y G.Z ℓ η δ S₁ w₁} {u v : Fin (S₁.degree+1) → Beam.Image}
    {m₁ : Fin (S₁.degree+1) → Option (Fin n)}
    (ha : ClassifiedArms G δ) (hp : p.Fixed r)
    (I : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center u)
    (I' : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center v)

lemma single_mass (z : space n →ₗ[ℝ] ℝ) (i : Fin k) (x : ℝ) :
    group B z (Pi.single i x) = if B.first i = z then x * B.W i else 0 := by
  change massAt _ _ _ = _
  rw [massAt,Finset.sum_filter,Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    simp [hj]
  simp

set_option maxHeartbeats 900000 in
theorem group_sum (hm : Sheet p m₁) (hf : ∀ i, ¬G.Y.nearTip ℓ (w₁ i)) (z : space n →ₗ[ℝ] ℝ) :
    group B z (∑ v ∈ p.sheet, vector ha m₁ hp v) =
    if B.first (index ha hp I) = z then
      (∫ t, G.F.gateProduct ℓ 0 (sites p m₁ I t) w₁) * B.W (index ha hp I) else 0 := by
  rw [map_sum,←sum_integral (walls hp hm.1) I hm G.F hf,Finset.sum_mul]
  have he (v : Fin (S₁.degree+1) → Beam.Image) :
      group B z (vector ha m₁ hp v) =
        if B.first (index ha hp I) = z then mass p G.F m₁ v * B.W (index ha hp I) else 0 := by
    unfold vector mass
    split
    next K =>
      have hs := index_eq ha hp I K hm
      rw [single_mass,hs.2.1,hs.2.2]
    simp
  simp_rw [he]
  by_cases hh : B.first (index ha hp I) = z <;> simp [hh]

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
