import Polygon.OrbitRouteFollow
import Polygon.OrbitSpatialRestrictedOperators

/-! # Uniform operator bounds for all unmarked stretches -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone CutOrder
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P}
    {Z : Slab} {C D : Cutoff}

lemma slot_count (S : Window.Schedule (P.n+1)) : S.degree+1 ≤ P.n+1 := by
  have he (u : List TimeSlot) : u.length ≤ (u.map TimeSlot.width).sum := by
    induction u with
    | nil => simp
    | cons i u ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons,add_comm]
      exact Nat.add_le_add (width_bounds i).1 ih
  rw [←S.length_eq]
  exact (he S.cuts).trans_eq S.duration

lemma steps_cap (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : TimeSlot) (K : Body) (h : ℝ),
      ‖doubleSteps Y.W Z hc hd P.t i K h‖ ≤ M := by
  classical
  choose M hM hm using doubles_bound Y.W Z hc hd P.t
  let U : Finset TimeSlot := {.ordinary .empty,.ordinary .wide,.ordinary .final,.test false,.test true}
  have hu (i : TimeSlot) : i ∈ U := by
    cases i with
    | ordinary p => cases p <;> simp [U]
    | test b => cases b <;> simp [U]
  refine ⟨1 + ∑ i ∈ U, M i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hM i)),
    fun i K h => ?_⟩
  exact (hm i K h).trans ((Finset.single_le_sum (f:=M) (fun i _ => hM i) (hu i)).trans
    (le_add_of_nonneg_left zero_le_one))

theorem restricted_cap (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {K : Body} {p : space N},
      Y.A.Valid K (displaced p) P.radius → Tail.Fan.NormalData K p →
      ∀ h : ℝ, 0 < h → ∀ (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
        (i : Fin (S.degree+1)), ‖Y.restrictedOp Z C D p h S w i‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := Y.steps_cap Z hc hd
  refine ⟨M,hM,?_⟩
  intro K p H G h hh S w i
  have he : Y.slotOp p Z C D h (S.label i,w i) =
      doubleSteps Y.W Z hc hd P.t (S.label i) K h * (Y.A.m (w i)).multiplier := by
    rw [TimeSlot.wave_eq]
    exact H.window G (Y.slot_confined hz (S.label i)).short
      ((S.label i).bandpass_away hc hd) hh _ _
  unfold restrictedOp
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Y.A.supportMask_norm _)).trans ?_)
  rw [he]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (Y.A.m (w i)).multiplier_bound).trans (hm _ K h))

theorem follow_uniform (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {K : Body} {p : space N},
      Y.A.Valid K (displaced p) P.radius → Tail.Fan.NormalData K p →
      ∀ h : ℝ, 0 < h → ∀ (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
      {r : ℕ} [NeZero r] {s : Finset (Fin (S.degree+1))} (hs : s.card = r) (i : Fin r),
      ‖(follow hs (Y.restrictedOp Z C D p h S w) i).prod‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := restricted_cap hz hc hd
  refine ⟨M^(P.n+1),one_le_pow₀ hM,?_⟩
  intro K p H G h hh S w r hr s hs i
  exact (follow_bound hs _ i hM (fun j _ => hm H G h hh S w j)).trans
    (pow_le_pow_right₀ hM (slot_count (P:=P) S))

theorem follow_moving (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ p in 𝓝 (0:space N),
      ∀ h : ℝ, 0 < h → ∀ (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
      {r : ℕ} [NeZero r] {s : Finset (Fin (S.degree+1))} (hs : s.card = r) (i : Fin r),
      ‖(follow hs (Y.restrictedOp Z C D p h S w) i).prod‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := follow_uniform hz hc hd
  refine ⟨M,hM,?_⟩
  filter_upwards [Y.fine.valid,normal_data hn hR] with p hp gp
  exact hm hp gp

end Polygon.Transfer.NormalForm.Sectors.Mesh
