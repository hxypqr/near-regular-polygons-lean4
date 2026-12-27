import Polygon.OrbitHexWave
import Polygon.OrbitHexWaveBig
import Polygon.OrbitHexWaveHolomorphic
import Polygon.TailMarked

/-! Actual frequency bounds on a fixed disk from the real fan change
of variables. Consequently no derivative, holomorphic extension or
spectral cluster bound is needed in the wave trace hypothesis. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Metric Tail OrbitMark OrbitFactor

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

theorem growth_of_forms {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ι : space 6 →L[ℝ] W} (H : AnalyticForms hn hR ι) (x : space 6) :
    ModeGrowth hn hR x := by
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
  refine ⟨min a d,(4 * ‖massCLM R he‖)^2,10*π,by positivity,by positivity,by positivity,?_⟩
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

theorem mode_discs (hn : 3 ≤ 6) (hR : Regular 6 R) (x : space 6) : ModeDiscs hn hR x :=
  (growth_of_forms (physical_pieces hn hR).smooth.change.fan.affine.analytic x).discs

theorem Expansion.closed (H : Expansion hn hR) : Hexagon.Physical.Bounds hn hR :=
  H.bounds (mode_discs hn hR)

theorem Patches.closed (H : Patches hn hR) : Hexagon.Physical.Bounds hn hR :=
  H.expansion.closed

end Polygon.Hexagon.Packet
