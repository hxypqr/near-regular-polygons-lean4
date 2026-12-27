import Polygon.OrbitHexWaveSommerfeldTemporalMesh

/-! All marked path groups may be restricted to total retarded duration
L up to a window of width (n+1)√h. The omitted part is negligible to
arbitrary order in the actual unscaled wave trace. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal

variable {C D : Cutoff} {N : ℕ} [NeZero N] {k d : ℕ}
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L}

lemma Subdivision.tube_eq (P : Subdivision hn hR L) (h : ℝ) :
    Temporal.tube (Fin (P.n+1)) h P.t =
      {U : Fin (P.n+1) → ℝ | |(∑ i, U i)-L| ≤ ((P.n:ℝ)+1)*√h} := by
  simp only [Temporal.tube,Fintype.card_fin,Nat.cast_add,Nat.cast_one,add_one_mul,P.duration]

namespace Mesh
variable (Y : Mesh P)

def timeGroup (hc : Away C) (hd : Away D) (x : space N) (c : Y.Classify k d)
    (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ w ∈ Y.retained with c w = i, ∫ X, Y.shortValue hc hd x h s w X

theorem single_duration (hc : Away C) (hd : Away D) (x : space N)
    (w : Y.Word) (q : ℝ) :
    Rate q (fun h s => Y.integral C D x h s w - ∫ X, Y.shortValue hc hd x h s w X) := by
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,_,hm⟩ := Y.shortValue_error hc hd x j
  apply Rate.lower _ hj.le
  refine ⟨(∫ X, ‖Y.A.spatialWeight w X‖)*M,?_⟩
  filter_upwards [hm] with h he s hs
  rw [Real.rpow_natCast,mul_assoc]
  exact (he s hs w).2

theorem localized_duration (hc : Away C) (hd : Away D) (x : space N)
    (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (q : ℝ) :
    Rate q (fun h s => Y.localized C D x c i h s - Y.timeGroup hc hd x c i h s) := by
  have he := Rate.sum (Y.retained.filter (fun w => c w = i))
    (fun w h s => Y.integral C D x h s w - ∫ X, Y.shortValue hc hd x h s w X)
    (fun w _ => Y.single_duration hc hd x w q)
  simpa only [Finset.sum_sub_distrib,localized,timeGroup] using he

end Mesh
end Polygon.Transfer.NormalForm.Sectors
