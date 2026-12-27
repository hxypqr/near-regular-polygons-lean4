import Polygon.OrbitHexWaveSommerfeldTraceGap
import Polygon.OrbitHexWavePatchPower

/-! Replacing the final global spectral band by a zero-centred local
window. The trace error decays faster than every power of the scale. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Transfer Tail OrbitMark

variable {C D : Cutoff} {δ : ℝ} {B : Body}

theorem replacement (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (hd : Away D) (hδ : 0 < δ) (x : space 6) (t : ℝ)
    {n : ℕ} (hn' : 4 ≤ n) (k : ℕ) :
    Rate k (fun h s =>
      let K := moving hn hR x h s
      let T := travel K hd h δ t ^ n
      bandTrace K C h T - Strict.trace (basis K) (T * travel K hc h δ 0)) := by
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨A,hA,ha⟩ := power_decay hd hσ hn'
  obtain ⟨M,hM,hm⟩ := rapid_local hc hδ (k+n)
  refine ⟨M*A*(∑' i,majorant i),?_⟩
  filter_upwards [hK,self_mem_nhdsWithin] with h hs hh s hS
  change 0 < h at hh
  let K := moving hn hR x h s
  have he := hm K 0 h hh
  rw [initial,one_mul] at he
  have hu := absolute hd K hh hδ t hn'
  have hl := hu.tsum_le_tsum (fun i => ha K (hs s hS) h δ t i hh hδ)
    (majorant_sum.mul_left (A/h^n))
  rw [tsum_mul_left] at hl
  refine (trace_gap (band_basis K C h) (diagonal K hc h δ 0) (power K hd h δ t n) hu).trans ?_
  refine (mul_le_mul he hl (tsum_nonneg fun _ => norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_natCast,pow_add]
  field_simp

end Polygon.Hexagon.Packet.Spectral.Window

