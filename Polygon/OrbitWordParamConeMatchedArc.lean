import Polygon.OrbitWordParamConeMatched
import Polygon.OrbitWordParamConePhysicalArc

/-! # Integrated physical kernels with the fixed gates of an actual stationary-phase plan -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors Tail.Fan Slab
variable {n m : ℕ} [NeZero n] {D : Circuit n (m+1)} {R : Body}
variable {C : Cutoff} {x : space n} {s : Arms m} {Y : Plan D C x}

theorem Plan.Matched.arc (H : Y.Matched) (hn : 5 ≤ n) (hR : Regular n R) (hd : inward D) (hs : Y.supports s)
    (hc : Away C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (W : Fin (m+1) → Slab.Local) (b : V m → ℂ),
      (∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ u in 𝓝 0, b u = 1) ∧
      ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ p : ℝ, C.band.weight p ≠ 0 →
        ∀ F : Anchored D (h • t • x) s p, ∀ a : V m → ℂ,
        IntegrableOn a (F.g '' F.U) → (∀ u, a u ≠ 0 → b u ≠ 0) →
        ‖actualIntegral D W (h • t • x) F a h -
           siteIntegral D (h • t • x) Y.P.gates F a h‖ ≤
          (∫ u in F.g '' F.U, ‖a u‖) * (B*h^j) := by
  obtain ⟨ε,hε,hp⟩ := hc
  obtain ⟨W,hG,hW,h⟩ := H.windows hn hR hd hs hρ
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

  intro j
  obtain ⟨B,hB,hc⟩ := integral_bound D W (half_pos hε) j
  refine ⟨B,hB,?_⟩
  have h₃ : 3 ≤ n := by omega
  filter_upwards [along_arc x (Metric.ball_mem_nhds 0 hr),along_arc x (normal_data h₃ hR),
    self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hz hh hpos hl t ht p hwt F a ha hm
  rw [←hG]
  refine hc (hh t ht) F a ha (fun u hu' => ?_) h hpos hl.le
  have hu : dist u 0 < r := by
    by_contra! hu
    exact hm u hu' (by rw [b.zero_of_le_dist hu,Complex.ofReal_zero])
  have hi := he (h • t • x,u) (by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨Metric.mem_ball.mp (hz t ht),hu⟩)
  exact ⟨hi.1,fun i => hi.2 i p (hp _ hwt)⟩


end Polygon.Transfer.NormalForm.Cone
