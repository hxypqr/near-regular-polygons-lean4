import Polygon.OrbitSeamTrace
import Polygon.OrbitAxisPartitionClock

/-! # Comparison on a physical word from identities before integration

The comparison below needs no rate or trace equality as input. A list of
pointwise chart and mask identities suffices, provided all slots are in
the indicated open direct or strictly diffractive regimes. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology Longitudinal CutOrder CornerPlan MeasureTheory
open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


open scoped Fin.CommRing
variable {n r j q : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n r j} {C D : Cutoff} {x : space n} {s : ℝ}
    {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {ℓ : ℝ}


open scoped Classical
set_option maxHeartbeats 800000

structure Matching
    (F : Mobile Y Z) (H : ∀ E, Isolated E → Synced E (T E)) (A : Origins B Y ℓ)
    (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E))
    {U : ∀ c : Y.Center, c.Box} (V : Fin q → Y.Piece U x r) where
  branches : F.Branches (T E) w (adjusted B hc) D x V
  index : Fin q → Fin j
  shift : Fin q → ℝ
  mask : Fin q → ℝ × ℝ → ℝ
  h₁ : ∀ u, Continuous (mask u)
  h₂ : ∀ u, HasCompactSupport (mask u)
  ho : ∀ u, (V u).c.order ≠ r → mask u = 0
  hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ u, let c := (V u).c
      ∀ h : c.order = r, B.length (index u) = ArmRecord.phaseLength (label h) (c.join.arm h) ∧
      B.W (index u) = flux h (c.join.arm h) ∧
      (∀ v, mask u v ≠ 0 → c.A.Spaced (fun _ => v.1)) ∧
      ∀ᵐ v : ℝ × ℝ, let y := c.F (Longitudinal.axis c.S.degree v)
        (V u).a (0,s) y = mask u v • (slotFrequency c.S (adjusted B hc) D y.2 * c.join.product y)
  hp : ∀ a, ∀ᵐ v : ℝ × ℝ, C.band.weight v.2 ≠ 0 →
      (∑ u, if index u = a then mask u (v.1 - shift u,v.2) else 0) =
      AxisPartition.wrap B.L (clockWeight F H A E w a) v.1

theorem Matching.compare {ι : Type}
    {F : Mobile Y Z} {H : ∀ E, Isolated E → Synced E (T E)} {A : Origins B Y ℓ}
    {hc : Away C} {hd : Surrounds D (adjusted B hc)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)}
    {U : ∀ c : Y.Center, c.Box} {V : Fin q → Y.Piece U x r}
    (G : Matching F H A hc hd E w V) (hcirc : ∀ a, A.X a B.L = A.X a 0)
    (h₅ : 5 ≤ n) (b : HilbertBasis ι ℂ Ambient) :
    (∀ i, (V i).c.S = T E ∧ HEq (V i).c.w w) ∧
    Rate ((r:ℝ)/2-3/4) (fun h s => F.localTrace (B:=B) (T:=T) b hc hd x E w h s -
      ∑ i, (V i).mass h s) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∑ i, (V i).value s = amount B F H A C x E w s := by
  refine ⟨G.branches.expansion.same, G.branches.trace h₅ b (adjusted_away B hc) hd, ?_⟩
  intro s hs
  exact value_sum_wrapped F H A E w hcirc hc hd V G.index G.shift G.mask G.h₁ G.h₂ G.ho
    (G.hf s hs) G.hp

end Polygon.Transfer.NormalForm.Sectors.Mobile
