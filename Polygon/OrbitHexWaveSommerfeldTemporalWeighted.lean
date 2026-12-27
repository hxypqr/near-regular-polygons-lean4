import Polygon.OrbitHexWaveSommerfeldTemporalGroup

/-! Localization in total duration commutes with every bounded
measurable spatial mask, with the same uniform error estimate. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal

variable {C D : Cutoff} {N : ℕ} [NeZero N] {k d : ℕ}
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L}

namespace Mesh
variable (Y : Mesh P) {b : (Fin (P.n+1) → Plane) → ℂ}

theorem weighted_joint (hb : Measurable b) (hu : ∀ X, ‖b X‖ ≤ 1)
    (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w : Y.Word,
      Integrable (fun z : CycleSpace P.n => b z.1 * Y.integrand C D x h s w z) ∧
      (∫ z : CycleSpace P.n, b z.1 * Y.integrand C D x h s w z) =
        ∫ X, b X * Y.siteValue C D x h s w X := by
  filter_upwards [Y.joint C D x] with h he s hs w
  have hi : Integrable (fun z : CycleSpace P.n => b z.1 * Y.integrand C D x h s w z)
      (volume.prod volume) :=
    (he s hs w).1.bdd_mul (c:=1) (hb.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hu _)
  refine ⟨hi,(integral_prod _ hi).trans ?_⟩
  simp only [packet_eq,integral_const_mul]
  rfl

theorem weighted_duration (hb : Measurable b) (hu : ∀ X, ‖b X‖ ≤ 1)
    (hc : Away C) (hd : Away D) (x : space N) (w : Y.Word) (q : ℝ) :
    Rate q (fun h s => (∫ z : CycleSpace P.n, b z.1 * Y.integrand C D x h s w z) -
      ∫ X, b X * Y.shortValue hc hd x h s w X) := by
  obtain ⟨a,ha,hg⟩ := Y.A.safe_near hn hR
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,_,hm⟩ := Y.A.transient_error (n:=P.n) Y.W hc hd ha j
  obtain ⟨_,_,hJ⟩ := Y.shortValue_error hc hd x j
  apply Rate.lower _ hj.le
  refine ⟨(∫ X, ‖Y.A.spatialWeight w X‖)*M,?_⟩
  filter_upwards [Y.weighted_joint hb hu C D x,Y.siteValue_eq C D x,Cone.along_arc x hg,
    hJ,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h he hv hg' hj' hh ht s hs
  change 0 < h at hh
  have hi := (hv s hs w).1.bdd_mul (c:=1) hb.aestronglyMeasurable (Eventually.of_forall hu)
  have hi' := (hj' s hs w).1.bdd_mul (c:=1) hb.aestronglyMeasurable (Eventually.of_forall hu)
  rw [(he s hs w).2,← integral_sub hi hi',Real.rpow_natCast,mul_assoc,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((Layout.spatialWeight_integrable Y.fine.smooth w).norm.mul_const _) ?_
  filter_upwards with X
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu X)).trans
    (hm _ _ (hg' s hs) _ _ w X hh ht.le)

def weightedTime (b : (Fin (P.n+1) → Plane) → ℂ) (hc : Away C) (hd : Away D)
    (x : space N) (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ w ∈ Y.retained with c w = i, ∫ X, b X * Y.shortValue hc hd x h s w X

theorem weighted_grouped (hb : Measurable b) (hu : ∀ X, ‖b X‖ ≤ 1)
    (hc : Away C) (hd : Away D) (x : space N)
    (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (q : ℝ) :
    Rate q (fun h s =>
      (∫ z : CycleSpace P.n, b z.1 * Y.grouped C D x c i h s z) -
      Y.weightedTime b hc hd x c i h s) := by
  let S := Y.retained.filter (fun w => c w = i)
  obtain ⟨M,hM⟩ := Rate.sum S (fun w h s =>
    (∫ z : CycleSpace P.n, b z.1 * Y.integrand C D x h s w z) -
      ∫ X, b X * Y.shortValue hc hd x h s w X)
    (fun w _ => Y.weighted_duration hb hu hc hd x w q)
  refine ⟨M,?_⟩
  filter_upwards [hM,Y.weighted_joint hb hu C D x] with h hm hi s hs
  simp only [grouped,Finset.mul_sum,weightedTime]
  rw [integral_finsetSum _ (fun w _ => (hi s hs w).1)]
  simpa only [S,Finset.sum_sub_distrib] using hm s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors
