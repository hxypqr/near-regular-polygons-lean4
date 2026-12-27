import Polygon.OrbitMobileTrace
import Polygon.OrbitHexWindowExactSyncTrace

/-! # Uniform trace estimates for the moving exterior multiplier

The multiplier is allowed to vary after the constants of the time-window
comparison have been chosen. Its norm is bounded by a fixed finite sum. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

lemma weighted_bound (z : space N) (a : Fin Y.A.count → ℂ) :
    ‖F.weighted z a‖ ≤ ∑ i, ‖a i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.G.m z i).multiplier_bound

private lemma propagate_bound_uniform {f : TimeSlot → OperatorFamily}
    (hf : ∀ i, UniformBound (f i)) {L : ℝ} (hL : 0 ≤ L) (l : List TimeSlot) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : Operators Ambient), ‖M‖ ≤ L → ∀ K h,
      ‖propagate f M l K h‖ ≤ B := by
  induction l with
  | nil => exact ⟨_,norm_nonneg (1 : Operators Ambient),fun _ _ _ _ => le_rfl⟩
  | cons a l ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨A,hA,ha⟩ := hf a
    refine ⟨A*L*B,by positivity,fun M hM K h => ?_⟩
    change ‖f a K h * M * propagate f M l K h‖ ≤ _
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (ha _ _) hM (norm_nonneg _) hA))
      (hb M hM K h) (norm_nonneg _) (by positivity))

private lemma propagate_error_uniform {f g : TimeSlot → OperatorFamily} {σ : ℝ}
    (hf : ∀ i, UniformBound (f i)) (hg : ∀ i, UniformBound (g i))
    (he : ∀ i, TraceError σ (f i) (g i)) {L : ℝ} (hL : 0 ≤ L)
    (l : List TimeSlot) (q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : Operators Ambient), ‖M‖ ≤ L →
      ∀ K : Body, σ ≤ spectralSlope K → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (X : Operators Ambient),
        ‖spatialTrace b (X * propagate f M l K h) -
          spatialTrace b (X * propagate g M l K h)‖ ≤ B * ‖X‖ * h^q := by
  induction l with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intros
    simp [propagate]
  | cons a l ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨T,hT,ht⟩ := propagate_bound_uniform hf hL l
    obtain ⟨E,hE,hE'⟩ := he a q
    obtain ⟨G,hG,hg'⟩ := hg a
    refine ⟨E*(L*T)+B*(G*L),by positivity,?_⟩
    intro M hM K hK h hh hu ι b X
    have hx := hE' K hK h hh hu b X (M * propagate f M l K h)
    have hy := hb M hM K hK h hh hu b (X * g a K h * M)
    have h₁ : ‖M * propagate f M l K h‖ ≤ L*T :=
      (norm_mul_le _ _).trans (mul_le_mul hM (ht M hM K h) (norm_nonneg _) hL)
    have h₂ : ‖X * g a K h * M‖ ≤ ‖X‖*G*L :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hg' K h) (norm_nonneg _))) hM
        (norm_nonneg _) (by positivity))
    simp only [propagate_cons,Pi.mul_apply,mul_assoc] at hx hy ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hx hy).trans ?_)
    rw [← mul_assoc X]
    calc
      _ ≤ E * (‖X‖ * (L*T*h^q)) + B * ((‖X‖*G*L)*h^q) := by gcongr
      _ = _ := by ring

/-- The scheduled trace before merging two successive propagators. -/
def scheduled (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    spatialTrace b (propagate (rawSteps Y.W hc hd P.t)
      (F.weighted (h • s • x) (Y.farMask r)) (T E).cuts (domain hn hR x h s) h)

theorem merge_rate (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hz : Z.Captures (P.t+P.t)) (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ) :
    Rate q (fun h s => F.scheduled b r T hc hd.away x h s -
      F.merged b r T hc hd.away x h s) := by
  let f (G : TimeSlot → OperatorFamily) E h s := spatialTrace b
    (propagate G (F.weighted (h • s • x) (Y.farMask r)) (T E).cuts (domain hn hR x h s) h)
  refine signed_rate (f (rawSteps Y.W hc hd.away P.t)) (f (doubleSteps Y.W Z hc hd.away P.t))
    fun E => ?_
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,_,hm⟩ := propagate_error_uniform (raw_bound Y.W hc hd.away P.t)
    (doubles_bound Y.W Z hc hd.away P.t) (slot_error hc hd Y.confined.captures hz hσ)
    (show 0 ≤ ∑ i, ‖Y.farMask r i‖ from Finset.sum_nonneg fun i _ => norm_nonneg _)
    (T E).cuts j
  apply Rate.lower _ hj.le
  refine ⟨M*‖(1:Operators Ambient)‖,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh hu s hs'
  rw [Real.rpow_natCast]
  simpa only [one_mul] using hm _ (F.weighted_bound (h • s • x) (Y.farMask r))
    _ (hs s hs') h hh hu.le b 1

end Polygon.Transfer.NormalForm.Sectors.Mobile
