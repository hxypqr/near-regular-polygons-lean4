import Polygon.OrbitHexWaveSommerfeldTemporalGroup
import Polygon.OrbitHexWaveSommerfeldTemporalPhase

/-! The localized operator trace is reduced to compact smooth
oscillatory frequency integrals, supported on near-compatible
total durations. All angle dependence remains in the retarded
kernel and no spatial derivatives are claimed here. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal
open scoped ContDiff

variable {C D : Cutoff} {N : ℕ} [NeZero N] {k d : ℕ}
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L}

lemma Subdivision.phase_slope (P : Subdivision hn hR L) (U Q : Fin (P.n+1) → ℝ) (b : ℝ) :
    HasDerivAt (fun s => Temporal.oscillation P.t U (fun i => Q i + s))
      ((∑ i, U i) - L) b := by
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,add_one_mul,P.duration] using
    Temporal.slope P.t U Q b

namespace Mesh
variable (Y : Mesh P)

def symbol (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word)
    (X : Fin (P.n+1) → Plane) (U : Fin (P.n+1) → ℝ) :=
  let p := h • s • x
  Temporal.amplitude Y.W (frequencyCut C D)
    (fun i => Tail.Fan.delta p (Y.A.edge (w i)))
    (fun i => centerFrame p (Y.A.edge (w i)) (X (previous i)))
    (fun i => centerFrame p (Y.A.edge (w i)) (X i)) h U

theorem symbol_regular (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) (w : Y.Word)
    (X : Fin (P.n+1) → Plane) (U : Fin (P.n+1) → ℝ) :
    ContDiff ℝ ∞ (Y.symbol C D x h s w X U) ∧ HasCompactSupport (Y.symbol C D x h s w X U) :=
  ⟨Temporal.amplitude_smooth _ _ _ _ _ (cut_away hc hd) _ _,
    Temporal.amplitude_compact _ _ _ _ _ _ _⟩

def nearDuration (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word)
    (X : Fin (P.n+1) → Plane) :=
  Y.A.taper (domain hn hR x h s) w X *
    ∫ U in {U : Fin (P.n+1) → ℝ | |(∑ i, U i)-L| ≤ ((P.n:ℝ)+1)*√h},
      ∫ Q, Y.symbol C D x h s w X U Q * Hexagon.Packet.phase (Temporal.oscillation P.t U Q/h)

theorem nearDuration_eq (hc : Away C) (hd : Away D) (x : space N) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (w : Y.Word) (X : Fin (P.n+1) → Plane) :
    Y.shortValue hc hd x h s w X = Y.nearDuration C D x h s w X := by
  rw [shortValue,Layout.transient,localizedTime,P.tube_eq,nearDuration]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  exact Temporal.response_prod _ _ _ _ _ (cut_away hc hd) hh P.t U

theorem localized_resolved (hc : Away C) (hd : Away D) (x : space N)
    (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (q : ℝ) :
    Rate q (fun h s => Y.localized C D x c i h s -
      ∑ w ∈ Y.retained with c w = i, ∫ X, Y.nearDuration C D x h s w X) := by
  obtain ⟨M,hM⟩ := Y.localized_duration hc hd x c i q
  refine ⟨M,?_⟩
  filter_upwards [hM,self_mem_nhdsWithin] with h he hh s hs
  have hu := he s hs
  simp only [timeGroup,nearDuration_eq Y hc hd x (show 0 < h from hh)] at hu
  exact hu

end Mesh
end Polygon.Transfer.NormalForm.Sectors
