import Polygon.OrbitStageAll

/-! # The enlarged pool contains every sampled passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff



theorem select_complete (h₅ : 5 ≤ n) (hℓ : 0 < ℓ)
    (δ : Accuracy Q) (hδ : ∀ S e X, Reference Q ℓ S e X → 0 < δ S e X)
    (hd : Extended ℓ δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ Q.radius ∧ ∀ G : Tuned B Q ℓ η, Classifies G δ →
      Nonempty (Complete G δ) := by
  filter_upwards [ready h₅ hℓ δ hδ,prescribed h₅ hℓ δ hδ,
    (eventually_le_nhds (Q.pos.trans Q.short)).filter_mono nhdsWithin_le_nhds]
    with η hr hp hη
  exact ⟨hη,fun G => complete hd (hr G.scale G.short) (hp G.short)⟩

namespace Complete

theorem measured (U : Complete G δ) (ha : ClassifiedArms G δ) (hd : Extended ℓ δ) (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled G.C hn hR h (s • x) -
      h^((r:ℝ)/2-1) • evaluate (tone B G.C (s • x)) (U.weights ha)) := by
  obtain ⟨M,hM⟩ := U.record.observed hd.1 x
  refine ⟨M,?_⟩
  filter_upwards [hM] with h hh s hs
  rw [U.evaluation ha hd x s hs]
  exact hh s hs

theorem physical (U : Complete G δ) (hη : η ≤ Q.radius)
    {A : PhysicalSamples B Q ℓ G.clock} (hf : Fitted A)
    (hc : ∀ E w i, A.Passage G.Y E w i → ¬G.Y.Overfull G.Z (G.clock E) w r)
    {E} {w : G.Y.SlotWord (G.clock E)} {i} (hp : A.Passage G.Y E w i) :
    ∃ hw : included G E w, (U.spot E w hw).Fixed r := by
  have hu := physical_code G.confined G.short hη G.scale hf hp
  have ho := hc E w i hp
  obtain ⟨he,t,ht,hp⟩ := hp
  have hw : included G E w := .inr ⟨fun j => (hp j).1,ho,hu⟩
  exact ⟨hw,U.fixed E w hw hu⟩

section
open Hexagon Hexagon.Physical
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}
    {G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η}
    {δ : Accuracy P}

theorem hex (U : Complete G δ) (hη : η ≤ P.radius)
    {A : HexSamples P ℓ G.clock} (hf : HexFitted A) (hc : A.FineClock)
    {E} {w : G.Y.SlotWord (G.clock E)} {i} (hp : A.Passage G.Y E w i) :
    ∃ hw : included G E w, (U.spot E w hw).Fixed 3 := by
  have hu := hex_code G.confined G.short hη G.scale hf hp
  have ho : ¬G.Y.Overfull G.Z (G.clock E) w 3 := hc.not_overfull hp
  obtain ⟨he,t,ht,hp⟩ := hp
  have hw : included G E w := .inr ⟨fun j => (hp j).1,ho,hu⟩
  exact ⟨hw,U.fixed E w hw hu⟩

end
end Complete

end Polygon.Transfer.NormalForm.Sectors.Unfold
