import Polygon.OrbitHexWaveCompress
import Polygon.OrbitHexWaveDecay
import Polygon.OrbitHexWaveSeries

/-! Derivatives of the actual spectral band from local holomorphic
bounds on the moments of one compact resolvent. These bounds do not
involve the cutoff, phase, trial lengths or degree. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark OrbitFactor Transfer Filter Topology

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {L : ℝ} {C : Cutoff} {x : space 6}

def spectralMode (hn : 3 ≤ 6) (hR : Regular 6 R) (x : space 6) (h : ℝ) (k : ℤ) (t : ℝ) :=
  mode (body hn hR (h • t • x)) h k

def ModeDiscs (hn : 3 ≤ 6) (hR : Regular 6 R) (x : space 6) : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ k, ∀ t ∈ window,
      Nonempty (Disc (c / (h * width k)) (B/h^4) (spectralMode hn hR x h k) t)

lemma Envelope.sum (D : Envelope C L) {h : ℝ} (hh : h ∈ Set.Ioc (0:ℝ) 1) (t : ℝ) :
    raw hn hR C L h (t • x) =
      ∑' k, fc (signal D.a D.p h) k * spectralMode hn hR x h k t := by
  let K := body hn hR (h • t • x)
  change _ = ∑' k, fc (signal D.a D.p h) k * mode K h k
  rw [← interchange K hh.1 _ (D.amplitude.summable D.smooth hh)]
  apply tsum_congr
  intro j
  have hp := (first_positive K).trans_le (eigen_ordered K (Nat.zero_le j))
  have hv := compress_mem hh.1 hp
  change kernel C L h (eigen K j) = _
  rw [D.agrees h hh.1 _ hp,(D.amplitude.expand D.smooth hh
    (show compress h (eigen K j) ∈ Set.Ioc (0:ℝ) 1 from ⟨hv.1,hv.2.le⟩)).tsum_eq]

theorem ModeDiscs.loss (H : ModeDiscs hn hR x) (D : Envelope C L) :
    Loss6 (fun h => raw hn hR C L h ∘ Wave.line x) := by
  obtain ⟨c,B,hc,hB,hF⟩ := H
  choose A _ hA using fun m => D.amplitude.rapid D.smooth (m+2)
  apply loss_of_series (A:=A) hc hB
  filter_upwards [hF,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hx hp hu
  have hh : h ∈ Set.Ioc (0:ℝ) 1 := ⟨hp,hu.le⟩
  exact ⟨spectralMode hn hR x h,fc (signal D.a D.p h),hx,fun m => hA m h hh,
    fun t _ => D.sum hh t⟩

end Polygon.Hexagon.Packet
