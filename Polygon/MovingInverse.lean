import Polygon.RegularityInverse
import Polygon.CapacityMovingModes
import Polygon.CapacityHelmAway
import Polygon.BridgeGroundWeight
import Polygon.OrbitHexWavePropagation

/-! # Reduction to two uniform estimates on moving sides and wave propagation -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Capacity.Dirichlet
  Hinge.Tent Clusters SideKernel
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel Dirichlet.separable

variable {n : ℕ} [NeZero n] {R : Body}

def MovingEstimates (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∀ {P K : ℕ → Body} {A : Body} [CompactSpace A.pts]
    (_he : P = Contact.Q hn hR ∘ K) (T : Setting A R P K) {M : LimitModes R} (_C : Converging T.family M),
      ∃ F : Side.Frames n R K, ClassicalEdge hn hR T.family F (groundWeight n R)

theorem MovingEstimates.helm {hn : 3 ≤ n} {hR : Regular n R} (H : MovingEstimates hn hR)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Atlas n R E}
    (hU : U.Q = Contact.Q hn hR) :
    HelmInputs hn hR U (canonical hn hR) (groundWeight n R) := by
  intro K _ A cA T
  have hc := U.close T.near_inner
  obtain ⟨ψ,hψ,M,hM⟩ := T.limiting_basis hc
  obtain ⟨C⟩ := (T.subseq hψ).converging (hc.subseq hψ) hM
  have he := H (show (U.Q ∘ K) ∘ ψ = Contact.Q hn hR ∘ (K ∘ ψ) by rw [hU]; rfl)
    (T.subseq hψ) C
  have ha : C.AwayBounds := (T.subseq hψ).family.away (hc.subseq hψ) C.ae C.lip C.pos
    (v := M.field) (fun p hp => (C.field_pos p hp).ne') C.field_tends
  obtain ⟨b,hr,hb⟩ := C.boundary hn hR
  exact ⟨ψ,hψ,C.toModes ha,b,hr,hb,he⟩

set_option maxHeartbeats 1500000 in
theorem moving_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (waves : WaveRemainders hn hR) (H : MovingEstimates hn hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  exact regularity_inverse hn hR waves _ (canonical_traces hn hR) _
    (actual_weight hn hR) (H.helm rfl) (actual_ground hn hR) (extension R 0)

theorem moving_small (hn : 3 ≤ n) (hR : Regular n R) (hl : n ≤ 4) (H : MovingEstimates hn hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α :=
  moving_inverse hn hR (WaveRemainders.small hn hR hl) H

theorem moving_hexagon (hR : Regular 6 R)
    (hw : Hexagon.Packet.Windows (by decide) hR) (H : MovingEstimates (by decide) hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon 6 P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent 6 α → Stability 6 R α := by
  refine moving_inverse (by decide) hR ⟨?_,fun _ h => False.elim (h rfl)⟩ H
  intro _
  exact hw.expansion

end Polygon
