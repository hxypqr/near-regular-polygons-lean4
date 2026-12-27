import Polygon.OrbitHexWaveActual
import Polygon.OrbitWordFormula

/-! Arbitrary polygon order. The trace of a compressed spectral curve
has local discs controlled by h and the Fourier frequency. -/
noncomputable section
namespace Polygon.Transfer.RealBand
open Real Filter Topology Metric OrbitMark OrbitFactor Hexagon.Packet

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {C : Cutoff} {x : space n}

def curveMode (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (h : ℝ) (k : ℤ) (t : ℝ) :=
  mode (body hn hR (h • t • x)) h k

def CurveDiscs (hn : 3 ≤ n) (hR : Regular n R) (x : space n) : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ k, ∀ t ∈ window,
      Nonempty (Disc (c / (h * width k)) (B/h^4) (curveMode hn hR x h k) t)

def CurveGrowth (hn : 3 ≤ n) {R : Body} (hR : Regular n R) (x : space n) : Prop :=
  ∃ r B M : ℝ, 0 < r ∧ 0 ≤ B ∧ 0 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ k : ℤ,
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧
      (∀ z ∈ ball (0:ℂ) r, ‖F z‖ ≤ (B/h^4)*Real.exp (M*width k)) ∧
      ∀ s : ℝ, |s| < r → F s = mode (body hn hR (s • x)) h k


theorem CurveGrowth.discs {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {x : space n}
    (H : CurveGrowth hn hR x) : CurveDiscs hn hR x := by
  obtain ⟨r,B,M,hr,hb,hm,hs⟩ := H
  refine ⟨r/4,B * Real.exp M * Real.exp (3*M),by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds
    (show (0:ℝ) < r/8 by positivity)).filter_mono nhdsWithin_le_nhds] with h hh hh'
  change 0 < h at hh
  intro k t ht
  obtain ⟨F,hf,hg,hreal⟩ := hs h hh k
  obtain ⟨G,_,hg0,hr0⟩ := hs h hh 0
  have hp := width_pos k
  have ha : |h*t| ≤ r/4 := by
    rw [abs_mul,abs_of_pos hh]
    have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    linarith [mul_le_mul_of_nonneg_left ht' hh.le]
  have hx (z : ℂ) (hz : z ∈ closedBall (t:ℂ) (r/4/(h*width k))) :
      (h:ℂ)*z ∈ ball (0:ℂ) r ∧
        ‖F ((h:ℂ)*z)‖ ≤ B/h^4 * Real.exp M * Real.exp (3*M) := by
    apply barrier_scaled hr ha (width_ge k) hm (by positivity) hf
    · intro w hw
      exact (hg w hw).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hm)) (Real.exp_pos _).le)
    · intro s hs'
      rw [hreal s hs']
      refine (mode_le_zero _ hh _).trans ?_
      rw [← hr0 s hs']
      simpa [width] using hg0 s (by simpa [mem_ball] using hs')
    · rw [mem_closedBall,dist_eq_norm] at hz
      rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le]
      refine (mul_le_mul_of_nonneg_left hz hh.le).trans (le_of_eq ?_)
      field_simp
  refine ⟨⟨fun z => F (h*z),?_,?_,?_⟩⟩
  · apply DifferentiableOn.diffContOnCl_ball _ (Set.Subset.refl _)
    exact hf.comp (show DifferentiableOn ℂ (fun z : ℂ => h*z) _ by fun_prop)
      (fun z hz => (hx z hz).1)
  · intro z hz
    refine (hx z (sphere_subset_closedBall hz)).2.trans (le_of_eq ?_)
    ring
  · have ht' : |h*t| < r := ha.trans_lt (by linarith)
    filter_upwards [(show ContinuousAt (fun u : ℝ => |h*u|) t by fun_prop).eventually
      (gt_mem_nhds ht')] with u hu
    rw [curveMode,← mul_smul,← hreal (h*u) hu,Complex.ofReal_mul]

theorem growth_of_forms {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ι : space n →L[ℝ] W} (H : Tail.AnalyticForms hn hR ι) (x : space n) :
    CurveGrowth hn hR x := by
  obtain ⟨E,F,aE,iE,cE,aF,iF,cF,e,b,J,f,he,hJ,h₀,hf,hw⟩ := H
  letI : Nontrivial F := ⟨b 0,0,b.orthonormal.ne_zero 0⟩
  letI : Nontrivial E := ⟨e 0,0,he.ne_zero 0⟩
  let g := fun z : ℂ => f (z • ι x)
  have hg : AnalyticAt ℂ g 0 := by
    apply AnalyticAt.comp (f := fun z : ℂ => z • ι x)
    · simpa only [zero_smul] using hf
    · exact analyticAt_id.smul analyticAt_const
  have hz : g 0 = (1,1) := by simp [g,h₀]
  have ha : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ g z ∧
      ‖(g z).1 - 1‖ ≤ 1/2 ∧ ‖(g z).2 - 1‖ ≤ 1/2 ∧
      ‖(g z).1‖ ≤ 2 ∧ ‖(g z).2‖ ≤ 2 := by
    have hu := hg.continuousAt.fst
    have hv := hg.continuousAt.snd
    filter_upwards [hg.eventually_analyticAt,
      (hu.sub continuousAt_const).norm.eventually_lt continuousAt_const
        (show ‖(g 0).1 - 1‖ < 1/2 by rw [hz];simp),
      (hv.sub continuousAt_const).norm.eventually_lt continuousAt_const
        (show ‖(g 0).2 - 1‖ < 1/2 by rw [hz];simp),
      hu.norm.eventually_lt continuousAt_const (show ‖(g 0).1‖ < 2 by rw [hz];simp),
      hv.norm.eventually_lt continuousAt_const (show ‖(g 0).2‖ < 2 by rw [hz];simp)]
      with z ha hb hc hd he
    exact ⟨ha.differentiableAt,hb.le,hc.le,hd.le,he.le⟩
  have ht : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 0) :=
    by simpa using (show ContinuousAt (fun s : ℝ => s • x) 0 by fun_prop).tendsto
  obtain ⟨a,hap,hA⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨d,hdp,hD⟩ := Metric.mem_nhds_iff.mp (ht.eventually hw)
  refine ⟨min a d,(4 * ‖Tail.massCLM R he‖)^2,10*π,by positivity,by positivity,by positivity,?_⟩
  intro h hh k
  refine ⟨fun z => waveTrace R b he J (g z).1 (g z).2 h k,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hf,ha,hb,_⟩ := hA (ball_subset_ball (min_le_left _ _) hz)
    exact (waveTrace_diff R b he J h k hf.fst hf.snd (pencil_inverse J h ha hb).1).differentiableWithinAt
  · intro z hz
    obtain ⟨_,ha,hb,hC,hB⟩ := hA (ball_subset_ball (min_le_left _ _) hz)
    exact waveTrace_norm R b he J _ _ h k ha hb hC hB
  · intro s hs
    obtain ⟨_,ha,hb,_⟩ := hA (show (s:ℂ) ∈ ball 0 a from
      by simpa [mem_ball] using hs.trans_le (min_le_left _ _))
    obtain ⟨U,hU⟩ := hD (show s ∈ ball 0 d from
      by simpa [mem_ball] using hs.trans_le (min_le_right _ _))
    refine waveTrace_real R b he J _ _ h k hJ (pencil_inverse J h ha hb).1 hh _ U ?_
    intro j
    simpa only [g,Complex.coe_smul,map_smul] using hU j

theorem mode_discs (hn : 3 ≤ n) (hR : Regular n R) (x : space n) : CurveDiscs hn hR x :=
  (growth_of_forms (Tail.physical_pieces hn hR).smooth.change.fan.affine.analytic x).discs

end Polygon.Transfer.RealBand
