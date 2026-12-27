import Polygon.OrbitWordParamConeCoordinates

/-! # Center control for the very same gates used in physical arrival windows -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors

lemma flip_identity (e : Bool) (u : Angle) :
    flipAngle e u = (u.1,signedAngle (u.1-u.2) (u.1-0) e) := by
  cases e <;> simp [flipAngle,signedAngle]
  ring

lemma Gate.flip (g : Gate) {u : Angle} (hu : 0 < u.1) (e : Bool) (r s h p : ℝ) :
    g.moving (flipAngle e u) r s h p = g.moving u r s h p := by
  rw [flip_identity,g.reverse _ _ _ hu]
  simp [signedAngle]

lemma Legal.flip_leading {u : Angle} (hu : Legal u) (e : Bool) :
    leading (flipAngle e u) = leading u := by
  rw [←(hu.flip e).value,←hu.value,flip_identity,kernel_reverse _ _ _ hu.positive]
  simp [signedAngle]

variable {u : Angle} {g : Gate} {e : Bool}

theorem RegularGate.control (G : RegularGate (flipAngle e u) a b g)
    (hu : Legal u) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ θ in 𝓝 u, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b,
      ∀ h p, 0 < h → ε ≤ p →
      ‖g.moving θ r s h p - ↑(leading u)‖ ≤ M * (h + dist θ u) := by
  obtain ⟨M,hM,he⟩ := G.uniform hε
  obtain ⟨K,S,hS,hK⟩ := hu.smooth.exists_lipschitzOnWith
  refine ⟨M+K,by positivity,?_⟩
  filter_upwards [hu.near,hS,(flip_cont e).tendsto u
    (Metric.closedBall_mem_nhds _ g.pos)] with θ hl hs' ht r hr s hs h p hh hp
  have ha := he _ ht (hl.flip _) r hr s hs h p hh hp
  rw [g.flip hl.positive,hl.flip_leading] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(leading θ):ℂ) _).trans ?_
  rw [←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm (leading θ) (leading u)]
  refine (add_le_add ha (hK.dist_le_mul _ hs' _ (mem_of_mem_nhds hS))).trans ?_
  nlinarith [mul_nonneg hM (dist_nonneg (x:=θ) (y:=u)),mul_nonneg K.coe_nonneg hh.le]

variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) {ε K : ℝ} {C : Cutoff}

def GatesControl (G : Gates m) (a b : ℝ) : Prop :=
  ∀ i e, Nonempty (RegularGate (flipAngle e (angles D i e)) a b (G i e))

lemma gates_control (hn : 5 ≤ n) (ha : 0 < a) :
    ∃ G, GatesControl D G a b := by
  choose G hG using fun i e => ((legal_angles D hn i e).flip e).regular_gate (b:=b) ha
  exact ⟨G,hG⟩

theorem GatesControl.motion {G : Gates m} (H : GatesControl D G a b) (hn : 5 ≤ n) (hε : 0 < ε) (K : ℝ) (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ θ : Field m, Near D K h θ →
      ∀ r s : Arms m, (∀ i, r i ∈ Set.Icc a b) → (∀ i, s i ∈ Set.Icc a b) →
      ∀ p, ε ≤ p → ‖mix D (changing G θ r s h p) - ↑(angular D)‖ ≤ M*√h := by
  choose B hB he using fun i e => (H i e).some.control (legal_angles D hn i e) hε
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
  refine ⟨M,hM,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with h he hh hu θ hn' r s hr hs' p hp
  change 0 < h at hh
  have hl : h ≤ √h := by rw [Real.le_sqrt hh.le hh.le,pow_two];exact mul_le_of_le_one_right hh.le hu.le
  refine hm _ ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr hu.le⟩ _ (fun i e => ?_)
  refine (he i e _ (hn' i e) _ (hr i) _ (hs' i) p hp).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hl (hn' i e)) (hB i e)

theorem GatesControl.prepare {G : Gates m} (H : GatesControl D G a b) (hn : 5 ≤ n) (ha : 0 < a) (hK : 0 ≤ K) (hc : Away C) :
    ∃ P : Prepared D C a b K, P.gates = G := by
  obtain ⟨ε,hε,he⟩ := hc
  obtain ⟨M,_,hg⟩ := H.motion D hn hε K hK
  refine ⟨⟨G,M,ha,?_⟩,rfl⟩
  filter_upwards [hg] with h hh θ hθ l s hs p hp
  rw [moving_center D G θ (hs.inside ha)]
  exact hh _ hθ _ _ (fun i => (hs i).1) (fun i => (hs (i-1)).2) p (he _ hp)


end Polygon.Transfer.NormalForm.Cone
