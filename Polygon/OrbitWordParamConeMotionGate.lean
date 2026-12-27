import Polygon.OrbitWordParamConeCoreRays

/-! # Physical windows simultaneously valid along the entire moving marked arc -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors Tail.Fan
namespace Slab
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) {s : Arms m} {R : Body}

theorem windows (hn : 5 ≤ n) (hR : Regular n R) (hd : inward D) (hs : D.Cuts s)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : Fin (m+1) → Local, (∀ i, duration D s i - ρ < (W i).W.lo ∧
      (W i).W.hi < duration D s i + ρ) ∧
      ∀ᶠ w in 𝓝 ((0,s) : Vars n m), Valid D W w.1.1 (atSite D w) := by
  have h₃ : 3 ≤ n := by omega
  choose W hl hh hu using fun i : Fin (m+1) => localized
    (fun e => (legal_angles D hn i e).flip e)
    (sub_pos.mpr (show s (i-1) < lengths D 0 (i-1) from (hs _).2)) (hs i).1 hρ
  refine ⟨W,fun i => ⟨hl i,hh i⟩,?_⟩
  have hv : ∀ᶠ w in 𝓝 ((0,s) : Vars n m), ∀ i e,
      coordinates D w.1.1 (atSite D w) i e ∈ (W i).U e := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun e =>
      coordinates_cont D hn hs i e (hu i e)
  have hz : Tendsto (fun w : Vars n m => w.1.1) (𝓝 (0,s)) (𝓝 0) := by
    exact (show Continuous (fun w : Vars n m => w.1.1) by fun_prop).tendsto (0,s)
  filter_upwards [near_sites D h₃ hd hs,hv,hz.eventually (normal_data h₃ hR)] with w hi hu h i
  refine ⟨h.gap _,(in_sector h _ _).mp (hi i).1,(in_sector h _ _).mp (hi i).2,fun e => ?_⟩
  rw [coordinates_eq D h hi]
  exact hu i e

lemma freq_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : V m), ∀ i, ∀ p : ℝ, ε ≤ p → ε/2 ≤ frequency p x i := by
  apply eventually_all.mpr
  intro i
  have h₁ : -(ε/2) < frequency 0 (0:V m) i := by rw [frequency_zero];dsimp;linarith
  filter_upwards [(freq_smooth (m:=m) 0 i).continuous.continuousAt.eventually
    (eventually_gt_nhds h₁)] with x hx p hp
  have he : frequency p x i = p + frequency 0 x i := by simp [frequency]
  rw [he]
  linarith

theorem spatial (hn : 5 ≤ n) (hR : Regular n R) (hd : inward D) (hs : D.Cuts s)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (W : Fin (m+1) → Local) (b : V m → ℂ),
      (∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ u in 𝓝 0, b u = 1) ∧
      ∀ᶠ z in 𝓝 (0 : space n), ∀ u, b u ≠ 0 →
        Valid D W z (atSite D ((z,u),s)) ∧ ∀ p : ℝ, ε ≤ p → ∀ i, ε/2 ≤ frequency p u i := by
  obtain ⟨W,hW,h⟩ := windows D hn hR hd hs hρ
  have hf : Tendsto (fun w : space n × V m => (w,s)) (𝓝 0) (𝓝 (0,s)) :=
    (show Continuous (fun w : space n × V m => (w,s)) by fun_prop).tendsto 0
  have hg : Tendsto (@Prod.snd (space n) (V m)) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hf.eventually h).and (hg.eventually (freq_near hε)))
  let b : ContDiffBump (0:V m) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨W,fun x => ↑(b x),hW,Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero,?_,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds _ b.rIn_pos] with x hx
    rw [b.one_of_mem_closedBall hx,Complex.ofReal_one]
  filter_upwards [Metric.ball_mem_nhds _ hr] with z hz x hx
  have hx' : dist x 0 < r := by
    by_contra! hu
    exact hx (by rw [b.zero_of_le_dist hu,Complex.ofReal_zero])
  have hi := he (z,x) (by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨Metric.mem_ball.mp hz,hx'⟩)
  exact ⟨hi.1,fun p hp i => hi.2 i p hp⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
