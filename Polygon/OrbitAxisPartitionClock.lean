import Polygon.OrbitAxisPartitionMasks
import Polygon.OrbitAxisSum

/-! # From a finite open cover of actual axes to the signed word integral -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology Longitudinal CutOrder CornerPlan MeasureTheory Set
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone OrbitMark OrbitFactor Shear
open scoped Fin.CommRing Classical ContDiff Manifold
variable {n r j q : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n r j} {C D : Cutoff} {x : space n} {s : ℝ}
    {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {ℓ : ℝ}

open AxisPartition

variable (F : Mobile Y Z) (H : ∀ E, Isolated E → Synced E (T E)) (A : Origins B Y ℓ)
    (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E))

def clockWeight (a : Fin j) (t : ℝ) := F.registered H ℓ 0 E w (A.X a t)

lemma clock_cont (a : Fin j) : ContinuousOn (clockWeight F H A E w a) (Icc 0 B.L) :=
  (F.registered_continuous H ℓ 0 w).comp_continuousOn (A.hX a)

theorem open_masks_interval (C : Cutoff) (i : Fin q → Fin j) (τ : Fin q → ℝ)
    (he : ∀ a, clockWeight F H A E w a 0 = 0 ∧ clockWeight F H A E w a B.L = 0)
    (U : Fin q → Set (ℝ × ℝ)) (hu : ∀ u, IsOpen (U u))
    (hc : ∀ a, ∀ v ∈ tsupport ((Icc 0 B.L).indicator (clockWeight F H A E w a)) ×ˢ
      tsupport C.band.weight, ∃ u, i u = a ∧ v ∈ U u) :
    ∃ m : Fin q → ℝ × ℝ → ℝ, (∀ u, Continuous (m u)) ∧ (∀ u, HasCompactSupport (m u)) ∧
      (∀ u v, m u v ≠ 0 → v+(τ u,0) ∈ U u) ∧
      ∀ a, ∀ᵐ v : ℝ × ℝ, C.band.weight v.2 ≠ 0 →
        (∑ u, if i u = a then m u (v.1-τ u,v.2) else 0) =
          (Icc 0 B.L).indicator (fun t => F.registered H ℓ 0 E w (A.X a t)) v.1 := by
  let g := fun a => (Icc 0 B.L).indicator (clockWeight F H A E w a)
  obtain ⟨f,_,_,_,h₁,h₂,hs,h⟩ := AxisPartition.masks C i τ g (fun a => clock_continuous
    (clock_cont F H A E w a) (he a).1 (he a).2) (fun a => clock_compact _) U hu hc
  exact ⟨AxisPartition.mask i τ g f,h₁,h₂,hs,fun a => Eventually.of_forall (h a)⟩

theorem open_masks (C : Cutoff) (i : Fin q → Fin j) (τ : Fin q → ℝ)
    (he : ∀ a, A.X a B.L = A.X a 0)
    (U : Fin q → Set (ℝ × ℝ)) (hu : ∀ u, IsOpen (U u))
    (hc : ∀ a, ∀ v ∈ tsupport (wrap B.L (clockWeight F H A E w a)) ×ˢ tsupport C.band.weight,
      ∃ u, i u = a ∧ v ∈ U u) :
    let g := fun a => wrap B.L (clockWeight F H A E w a)
    ∃ f : Fin q → ℝ × ℝ → ℝ, (∀ u, ContDiff ℝ ∞ (f u)) ∧
      (∀ u, HasCompactSupport (f u)) ∧ (∀ u, tsupport (f u) ⊆ U u) ∧
      (∀ u, Continuous (AxisPartition.mask i τ g f u)) ∧ (∀ u, HasCompactSupport (AxisPartition.mask i τ g f u)) ∧
      (∀ u v, AxisPartition.mask i τ g f u v ≠ 0 → v+(τ u,0) ∈ U u) ∧
      ∀ a, ∀ v : ℝ × ℝ, C.band.weight v.2 ≠ 0 →
        (∑ u, if i u = a then AxisPartition.mask i τ g f u (v.1-τ u,v.2) else 0) = g a v.1 := by
  intro g
  exact AxisPartition.masks C i τ g (fun a => wrap_continuous B.pos (clock_cont F H A E w a)
    (by unfold clockWeight; rw [he])) (fun _ => wrap_compact ..) U hu hc

theorem value_sum_wrapped (he : ∀ a, A.X a B.L = A.X a 0) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    {U : ∀ c : Y.Center, c.Box} (V : Fin q → Y.Piece U x r)
    (i : Fin q → Fin j) (τ : Fin q → ℝ) (m : Fin q → ℝ × ℝ → ℝ)
    (h₁ : ∀ u, Continuous (m u)) (h₂ : ∀ u, HasCompactSupport (m u))
    (ho : ∀ u, (V u).c.order ≠ r → m u = 0)
    (hf : ∀ u, let c := (V u).c
      ∀ h : c.order = r, B.length (i u) = ArmRecord.phaseLength (label h) (c.join.arm h) ∧
      B.W (i u) = flux h (c.join.arm h) ∧
      (∀ v, m u v ≠ 0 → c.A.Spaced (fun _ => v.1)) ∧
      ∀ᵐ v : ℝ × ℝ, let y := c.F (Longitudinal.axis c.S.degree v)
        (V u).a (0,s) y = m u v • (slotFrequency c.S (adjusted B hc) D y.2 * c.join.product y))
    (hp : ∀ a, ∀ᵐ v : ℝ × ℝ, C.band.weight v.2 ≠ 0 →
      (∑ u, if i u = a then m u (v.1 - τ u,v.2) else 0) =
      wrap B.L (clockWeight F H A E w a) v.1) :
    ∑ u, (V u).value s = amount B F H A C x E w s := by
  have he' (u) : (V u).value s = ∫ v, m u v • channelAt B C x s (i u) v.2 := by
    unfold Mesh.Piece.value
    split
    next h =>
      obtain ⟨hl,hw,hu,ha⟩ := hf u h
      exact (V u).c.lead_mixed _ h _ hl hw x s (V u).a (m u) hc hd hu ha
    next h => simp [ho u h]
  simp_rw [he']
  rw [translated_channels i τ m (fun a => wrap B.L (clockWeight F H A E w a)) h₁ h₂ hp]
  unfold amount
  apply Finset.sum_congr rfl
  intro a _
  rw [wrap_integral B.pos (clock_cont F H A E w a) (by unfold clockWeight; rw [he])]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Mobile
