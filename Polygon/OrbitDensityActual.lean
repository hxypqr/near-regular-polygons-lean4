import Polygon.OrbitDensityGate

/-! # A single smooth folded amplitude for all orders and moving directions -/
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
variable (c : Y.Center) (F : Mobile Y Z)
open Coherent.Moving Metric Unfold
variable {m : Fin (c.S.degree+1) → Option (Fin N)} {r δ d : ℝ}

def Represents (V : Y.SeriesBundle Z c.S c.w c.J)
    (C D : Cutoff) (m : Fin (c.S.degree+1) → Option (Fin N))
    (a : ℝ) (b : c.Field → ℝ) : Prop :=
  ∀ x : space N, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ k v,
    c.sectionSymbol x V C D k (c.wallGate F m a) b (h,s) v =
      (a:ℂ) * Unfold.gate F c.w m (h • s • x) v.1 *
        Y.freeInterpolation c.S c.w c.J V c.l C D k (h,h • s • x,v)

set_option maxHeartbeats 1500000 in
theorem folded_symbol (hr : c.Room (c.V,c.p)) (hp : c.p = 1) (a : ℝ)
    (h₁ : 0 < d) (h₂ : δ ≤ d/2) (h₃ : d < r)
    (hs : ∀ j, Y.A.supports (c.w j) ⊆ closedBall (c.V j) δ)
    (hm : ∀ j i, m j = some i → c.V j ∈ Shear.Billiard.edge 0 i)
    (ht : ∀ i, diskChart 0 R (c.V i) r (m i))
    (hu : ∀ v ∈ closedBall (c.V,c.p) d, ∀ᶠ y in 𝓝 v, c.Good (c.boxFor 0) y)
    (V : Y.SeriesBundle Z c.S c.w c.J) (ho : ∀ i hi, (V i hi).OpenTable)
    (hc : Away C) (hd : Away D) (hb : Mesh.InBand C D δ) :
    ∃ b : c.Field → ℝ, (∀ x, c.Subordinate (c.boxFor x) V C D (c.wallGate F m a) b) ∧
      HasCompactSupport b ∧ c.Represents F V C D m a b := by
  have he := c.wallGate_enclosed F hr a h₁ h₂ hs hm
  have hk : IsCompact (c.patch d) := (isCompact_closedBall _ _).inter_right c.touch_closed
  obtain ⟨b,A,hb',_,hK⟩ := c.subordinate_plateau (c.boxFor 0) (c.wallGate F m a) V ho hc hd
    (c.wallGate_real F a) he.follows (c.patch d) hk
    (fun v hv => hu v hv.1) (fun _ hv => hv.2) (c.wallGate_smooth F a ht h₃)
    isOpen_univ (fun _ _ => mem_univ _)
  exact ⟨b,switch_box A,hb',c.agree hp h₁ (by linarith : δ ≤ d) hb he (c.tube hk hK) V⟩

lemma centered_disks (hc : Y.Centered c.S c.w c.V δ)
    (hw : c.w ∈ Y.surviving r Z c.S) :
    ∀ j, Y.A.supports (c.w j) ⊆ closedBall (c.V j) δ := by
  intro j
  exact closure_minimal (hc.mask hw j) isClosed_closedBall

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
