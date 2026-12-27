import Polygon.OrbitDensitySymbols

/-! # Exact equality of the physical axis density and the localized symbol -/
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


def Full (C D : Cutoff) (g : c.Gate) (b : c.Field → ℝ) : Prop :=
  ∀ v : CycleSpace c.S.degree, g 0 v.1 ≠ 0 → slotFrequency c.S C D v.2 ≠ 0 → b (0,0,v) = 1

lemma Full.read {c : Y.Center} {V : Y.SeriesBundle Z c.S c.w c.J} {b : c.Field → ℝ}
    {g : c.Gate} {U : c.Box} (H : c.Full C D g b)
    (A : c.Subordinate U V C D g b) (hg : c.RealGate g)
    (h : c.Flat) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (x : space N) (k : ℕ) (s : ℝ) (v : ℝ × ℝ) :
    let y := c.F (Longitudinal.axis c.S.degree v)
    c.sectionSymbol x V C D k g b (0,s) y = g 0 y.1 *
      (slotFrequency c.S C D y.2 * c.join.product y) := by
  dsimp only
  rw [A.readout h hz]
  simp only [sectionMask,Complex.real_smul,Complex.ofReal_mul,axisSite]
  rw [hg _]
  let y := c.F (Longitudinal.axis c.S.degree v)
  by_cases hf : slotFrequency c.S C D y.2 = 0
  · unfold y at hf
    simp [hf]
  by_cases he : g 0 y.1 = 0
  · unfold y at he
    simp [he]
  rw [H y he hf,Complex.ofReal_one,one_mul]

set_option maxHeartbeats 1500000 in
theorem full_symbol (hr : c.Room (c.V,c.p)) (hp : c.p = 1) (a : ℝ)
    (h₁ : 0 < d) (h₂ : δ ≤ d/2) (h₃ : d < r)
    (hs : ∀ j, Y.A.supports (c.w j) ⊆ closedBall (c.V j) δ)
    (hm : ∀ j i, m j = some i → c.V j ∈ Shear.Billiard.edge 0 i)
    (ht : ∀ i, diskChart 0 R (c.V i) r (m i))
    (hu : ∀ v ∈ closedBall (c.V,c.p) d, ∀ᶠ y in 𝓝 v, c.Good (c.boxFor 0) y)
    (V : Y.SeriesBundle Z c.S c.w c.J) (ho : ∀ i hi, (V i hi).OpenTable)
    (hc : Away C) (hd : Away D) (hb : Mesh.InBand C D δ) :
    ∃ b : c.Field → ℝ, (∀ x, c.Subordinate (c.boxFor x) V C D (c.wallGate F m a) b) ∧
      HasCompactSupport b ∧ c.Full C D (c.wallGate F m a) b ∧ c.Represents F V C D m a b := by
  have he := c.wallGate_enclosed F hr a h₁ h₂ hs hm
  have hk : IsCompact (c.patch d) := (isCompact_closedBall _ _).inter_right c.touch_closed
  obtain ⟨b,A,hb',_,hK⟩ := c.subordinate_plateau (c.boxFor 0) (c.wallGate F m a) V ho hc hd
    (c.wallGate_real F a) he.follows (c.patch d) hk
    (fun v hv => hu v hv.1) (fun _ hv => hv.2) (c.wallGate_smooth F a ht h₃)
    isOpen_univ (fun _ _ => mem_univ _)
  refine ⟨b,switch_box A,hb',?_,c.agree hp h₁ (by linarith : δ ≤ d) hb he (c.tube hk hK) V⟩


  intro v hv hh
  obtain ⟨h₄,h₅⟩ := he.self_of_nhds _ hv
  exact (hK _ (c.patch_mem hp h₁ (by linarith : δ ≤ d) hb v hh h₄ h₅)).self_of_nhds

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
