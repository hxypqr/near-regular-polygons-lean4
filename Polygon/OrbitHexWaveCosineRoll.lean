import Polygon.OrbitHexWaveSlicing
import Polygon.OrbitHexWaveCosineTail
import Polygon.OrbitHexWaveTraceError

/-! A complete schedule using the short-time cosine propagators.
All discarded time tails are combined before the final trace. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology Transfer Tail OrbitMark Finset
attribute [local instance] pathFinite

variable {C D : Cutoff} {δ : ℝ}

def travel (K : Body) (hd : Away D) (h δ t : ℝ) := localCos K hd t h δ

lemma bandTrace_sub (K : Body) (C : Cutoff) {h : ℝ} (hh : 0 < h)
    (A B : Operators (Mass K)) :
    bandTrace K C h (A-B) = bandTrace K C h A - bandTrace K C h B := by
  obtain ⟨N,hN⟩ := band_finite K C hh
  simp_rw [bandTrace_fin K C N hN,_root_.sub_apply,inner_sub_right,Finset.sum_sub_distrib]

theorem Surrounds.roll_estimate (H : Surrounds D C) (hd : 0 < δ) (N : ℕ) :
    ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (K : Body) (l : List Step), l.length ≤ N →
      ‖roll K (nested K D h) l - roll K (travel K H.away h δ) l‖ ≤ M*h^3 := by
  obtain ⟨M,hM,he⟩ := rapid_local H.away hd 3
  have hz : Tendsto (fun h : ℝ => M*h^3) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => M * h ^ 3) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  refine ⟨M*3^N,?_⟩
  filter_upwards [self_mem_nhdsWithin,hz.eventually (eventually_lt_nhds zero_lt_one)]
    with h hh hu K l hl
  change 0 < h at hh
  have hv := roll_error (G:=travel K H.away h δ) (show 0 ≤ M*h^3 by positivity) hu.le
    (H.nested_bound K h) (fun t => he K t h hh) l
  rw [mul_right_comm M]
  exact hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hl) (by positivity))

variable {R : Body}

def localWord (K : Body) (C : Cutoff) (hd : Away D) (h δ : ℝ) (l : List Step)
    (p : Paths l) := bandTrace K C h (sliced K (travel K hd h δ) l p)

theorem Surrounds.remainder (H : Surrounds D C) (hd : 0 < δ)
    (hn : 3 ≤ 6) (hR : Regular 6 R) (x : space 6) (L : ℝ)
    (l : ℝ → ℝ → List Step) (ht : ∀ h s, time (l h s) = L)
    (N : ℕ) (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, (l h s).length ≤ N) :
    Residual hn hR C x (fun h s => raw hn hR C L h (s • x) -
      ∑ p : Paths (l h s), localWord (moving hn hR x h s) C H.away h δ (l h s) p) := by
  obtain ⟨M,hM⟩ := H.roll_estimate hd N
  refine ⟨M,?_⟩
  filter_upwards [hl,hM,self_mem_nhdsWithin] with h hL hB hh s hs
  change 0 < h at hh
  let K := moving hn hR x h s
  refine ⟨_,hB K (l h s) (hL s hs),?_⟩
  unfold localWord
  rw [← bandTrace_sum K C hh,sliced_resolution,bandTrace_sub K C hh,physical_trace]
  unfold bandTrace
  rw [H.resolve,ht]
  rfl

end Polygon.Hexagon.Packet.Spectral
