import Polygon.OrbitHexWaveRegion

/-! Strong continuity and agreement of the canonical cosine flow with
all sufficiently large bounded models. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Metric Set Tail Transfer

variable (S : Region) {c : Plane} {r δ : ℝ} {m : FilterMask}

lemma stabilize (hm : m.InBall c r) (hr : 0 < r) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      S.wave m t = padded (S.cap n) (doubleCos (S.cap n) t) * m.multiplier := by
  filter_upwards [S.capture c (r+T+1)] with n hn t ht using
    hn.wave hm hr (by linarith)

lemma wave_strong (hm : m.InBall c r) (hr : 0 < r) (x : Ambient) :
    Continuous (fun t => S.wave m t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n,hn⟩ := (S.stabilize hm hr (|t|+1)).exists
  let K := S.cap n
  let y := (Spectral.closed K).orthogonalProjectionOnto (m.multiplier x)
  have hc : Continuous (fun u => (Spectral.closed K).subtypeL (doubleCos K u y)) :=
    (Spectral.closed K).subtypeL.continuous.comp (doubleCos_continuous K y)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (show |t| < |t|+1 by linarith))] with u hu
  rw [hn u hu.le]
  rfl

lemma wave_bound (hm : m.InBall c r) (hr : 0 < r) (t : ℝ) (x : Ambient) :
    ‖S.wave m t x‖ ≤ 2 * ‖x‖ := by
  obtain ⟨n,hn⟩ := (S.stabilize hm hr |t|).exists
  let K := S.cap n
  rw [hn t le_rfl]
  have hx : ‖m.multiplier x‖ ≤ ‖x‖ := (m.clip_le x).trans_eq (one_mul _)
  exact (doubleCos_norm K ((Spectral.closed K).orthogonalProjectionOnto (m.multiplier x)) t).trans
    (mul_le_mul_of_nonneg_left (((Spectral.closed K).norm_orthogonalProjectionOnto_apply_le _).trans hx)
      (by norm_num))

lemma wave_limit (hm : m.InBall c r) (hr : 0 < r) (t : ℝ) (x : Ambient) :
    Tendsto (fun n => padded (S.cap n) (doubleCos (S.cap n) t) (m.multiplier x)) atTop
      (𝓝 (S.wave m t x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.stabilize hm hr |t|] with n hn using DFunLike.congr_fun (hn t le_rfl) x

lemma window_formula (hm : m.InBall c r) (hr : 0 < r)
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) (x : Ambient) :
    S.window m hD h δ t x =
      ∫ τ in near h δ, signal hD τ • S.wave m (t + 2*π*h*τ) x := by
  obtain ⟨n,hn⟩ := (S.capture c (r+(|t|+δ))).exists
  rw [hn.window hm hr hd le_rfl hD h]
  let K := S.cap n
  let y := (Spectral.closed K).orthogonalProjectionOnto (m.multiplier x)
  change (Spectral.closed K).subtypeL (localCos K hD t h δ y) = _
  rw [localCos,superposition_apply,
    ← (Spectral.closed K).subtypeL.integral_comp_comm (density_integrable K hD t h y).integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (near_measurable h δ)] with τ hτ
  have hu : r + |t+2*π*h*τ| < r+(|t|+δ) := by
    change |2*π*h*τ| < δ at hτ
    linarith [abs_add_le t (2*π*h*τ)]
  rw [hn.wave hm hr hu,density,map_smul]
  rfl

end Polygon.Hexagon.Packet.Spectral.Region
