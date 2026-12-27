import Polygon.OrbitSpatialRepresented
import Polygon.OrbitSpatialGap

/-! # One positive accuracy for all reference patches, labels and schedules -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric


lemma compact_reference (P : Subdivision hn hR L) (r : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) : IsCompact {X | Reference P r S e X} := by
  have hk : IsCompact {X : Fin (S.degree+1) → Plane |
      ∀ i, X i ∈ outerRegion N (body hn hR 0) r} := by
    simpa [Set.pi,Set.setOf_forall] using
      (isCompact_pi_infinite (s:=fun _ : Fin (S.degree+1) =>
        outerRegion N (body hn hR 0) r) (fun _ => outer_compact N _ r))
  apply hk.inter_right
  change IsClosed {X | TimedFlights e (elapsed P S) X}
  simp only [TimedFlights,setOf_forall]
  exact isClosed_iInter fun i =>
    (flight_closed (e i) (elapsed P S i)).preimage
      (show Continuous (fun X : Fin (S.degree+1) → Plane => (X (previous i),X i)) by fun_prop)

abbrev Accuracy (P : Subdivision hn hR L) :=
  ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) →
    (Fin (S.degree+1) → Plane) → ℝ

theorem uniform_reference (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P r S e X → 0 < ρ S e X) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ S e X, Reference P r S e X →
      ∃ V, Reference P r S e V ∧ η < ρ S e V ∧ dist X V < ρ S e V := by
  apply eventually_all.mpr
  intro S
  apply eventually_all.mpr
  intro e
  change ∀ᶠ η in 𝓝 (0:ℝ), ∀ X ∈ {X | Reference P r S e X},
    ∃ V, Reference P r S e V ∧ η < ρ S e V ∧ dist X V < ρ S e V
  apply (compact_reference P r S e).eventually_forall_of_forall_eventually
  intro X hX
  have hp := hρ S e X hX
  have ha : ∀ᶠ y : ℝ × (Fin (S.degree+1) → Plane) in 𝓝 (0,X), y.1 < ρ S e X :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds hp)
  have hb : ∀ᶠ y : ℝ × (Fin (S.degree+1) → Plane) in 𝓝 (0,X), dist y.2 X < ρ S e X :=
    (continuous_snd.dist continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  exact (ha.and hb).mono fun _ h => ⟨X,hX,h⟩

end Polygon.Transfer.NormalForm.Sectors

