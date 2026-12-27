import Polygon.OrbitWordParamConeIdentity
import Polygon.OrbitWordParamConePhase

/-! # Signed sums of moving angular data over all sheets of the circuit -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

abbrev Field (m : ℕ) := Fin (m+1) → Bool → Angle
variable {n : ℕ} [NeZero n] (D : Circuit n (m+1)) {a b ε : ℝ}

def angles : Field m := fun i e => (wedge n,D.angle i e)

lemma legal_angles (hn : 5 ≤ n) (i : Fin (m+1)) (e : Bool) :
    Legal (angles D i e) := ⟨wedge_pos hn,Front.separation D i e⟩

def Near (K h : ℝ) (θ : Field m) : Prop :=
  ∀ i e, dist (θ i e) (angles D i e) ≤ K*√h

def changing (G : Gates m) (θ : Field m) (r s : Arms m) (h p : ℝ)
    (i : Fin (m+1)) (e : Bool) :=
  (G i e).moving (θ i e) (r i) (s i) h p

theorem motion_control (hn : 5 ≤ n) (ha : 0 < a) (hε : 0 < ε) (K : ℝ) (hK : 0 ≤ K) :
    ∃ (G : Gates m) (M : ℝ), 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ θ : Field m, Near D K h θ →
      ∀ r s : Arms m, (∀ i, r i ∈ Set.Icc a b) → (∀ i, s i ∈ Set.Icc a b) →
      ∀ p, ε ≤ p → ‖mix D (changing G θ r s h p) - ↑(angular D)‖ ≤ M*√h := by
  choose G B hB he using fun i e => (legal_angles D hn i e).control (b:=b) ha hε
  obtain ⟨M,hM,hm⟩ := mixture D (fun i e => B i e * (1+K))
    (fun i e => mul_nonneg (hB i e) (by positivity))
  have hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i e, ∀ u : Angle,
      dist u (angles D i e) ≤ K*√h → ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      ∀ p, ε ≤ p → ‖(G i e).moving u r s h p - face D i e‖ ≤ B i e * (h + dist u (angles D i e)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro e
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (he i e)
    have ht : Tendsto (fun h => K*√h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((show Continuous (fun h => K*√h) by fun_prop).continuousWithinAt
        (s:=Set.Ioi 0) (x:=0)).tendsto
    filter_upwards [ht.eventually (gt_mem_nhds hd),self_mem_nhdsWithin] with h hh hp u hu r hr s hs' p hq
    exact hd' (show u ∈ Metric.ball (angles D i e) d from hu.trans_lt hh) r hr s hs' h p hp hq
  refine ⟨G,M,hM,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with h he hh hu θ hn' r s hr hs' p hp
  change 0 < h at hh
  have hl : h ≤ √h := by rw [Real.le_sqrt hh.le hh.le,pow_two];exact mul_le_of_le_one_right hh.le hu.le
  refine hm _ ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr hu.le⟩ _ (fun i e => ?_)
  refine (he i e _ (hn' i e) _ (hr i) _ (hs' i) p hp).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hl (hn' i e)) (hB i e)

end Cone

end Polygon.Transfer.NormalForm
