import Polygon.OrbitDensityCertified

/-! # Stationary expansion with the unmodified full-plane axial density -/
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
variable (I : Seed P S e X l) (F : Mobile Y Z) (hw : Y.A.edge ∘ w = e)
    (m : Fin (S.degree+1) → Option (Fin N)) (C D : Cutoff)

/-- No cutoff, interpolation order, or series extension is present in this coefficient. -/
def amount (x : space N) (s : ℝ) :=
  let c := I.atWord hw
  c.lead (c.boxFor x) x (fun _ v => (Unfold.weight m:ℂ) * Unfold.gate F w m 0 v.1 *
    (slotFrequency S C D v.2 * c.join.product v)) s

variable {I F hw m C D}
    {V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)}

set_option maxHeartbeats 1600000 in
theorem amount_eq (hz : Confined Y.A P.radius (P.t+P.t) Z) (x : space N)
    {W : Y.SeriesBundle Z (I.atWord hw).S (I.atWord hw).w (I.atWord hw).J}
    {b : (I.atWord hw).Field → ℝ}
    (A : (I.atWord hw).Subordinate ((I.atWord hw).boxFor x) W C D
      ((I.atWord hw).wallGate F m (Unfold.weight m)) b)
    (H : (I.atWord hw).Full C D ((I.atWord hw).wallGate F m (Unfold.weight m)) b)
    (k : ℕ) (s : ℝ) :
    let c := I.atWord hw
    c.lead (c.boxFor x) x (c.sectionSymbol x W C D k (c.wallGate F m (Unfold.weight m)) b) s =
      I.amount F hw m C D x s := by
  dsimp only [amount,Center.lead]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only [Join.coefficient]
  rw [H.read A ((I.atWord hw).wallGate_real F _) (I.flat hw) hz x k s v]
  rfl

set_option maxHeartbeats 1600000 in
theorem Certified.expansion (A : I.Certified F hw m (Unfold.weight m) V C D)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (x : space N) (k : ℕ) :
    let J := directSet e (elapsed P S) X
    Rate ((Jᶜ.card:ℝ)/2) (fun h s =>
      Unfold.mass F S w X J m V l C D x k h s - h^((Jᶜ.card:ℝ)/2-1) • I.amount F hw m C D x s) := by
  obtain ⟨W,b,hA,_,H,hM⟩ := A.mass
  have he := (I.atWord hw).boxFor_valid x _ ((hA x).symbol_smooth x k)
  rw [I.order hw] at he
  obtain ⟨M,h⟩ := he
  refine ⟨M,?_⟩
  filter_upwards [h,hM x] with t ht hm s hs
  have he' := ht s hs
  rw [hm s hs k, amount_eq hz x (hA x) H k s] at he'
  exact he'

theorem Certified.rate (A : I.Certified F hw m (Unfold.weight m) V C D)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (x : space N) (k : ℕ) :
    let J := directSet e (elapsed P S) X
    Rate ((Jᶜ.card:ℝ)/2-3/4) (fun h s =>
      Unfold.mass F S w X J m V l C D x (truncationOrder S k) h s -
        h^((Jᶜ.card:ℝ)/2-1) • I.amount F hw m C D x s) :=
  (A.expansion hz x (truncationOrder S k)).lower (sub_le_self _ (by norm_num))

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
