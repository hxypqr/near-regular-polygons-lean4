import Polygon.OrbitHexWaveSommerfeldTraceReplace

/-! Uniform trace asymptotics to every order for a fixed number of slices. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Transfer Tail OrbitMark Charts

variable {C D : Cutoff} {δ : ℝ} {B : Body}

theorem power_rapid (hn : 3 ≤ 6) (hR : Regular 6 B)
    (H : Surrounds D C) (hδ : 0 < δ) (x : space 6) (L t : ℝ)
    (n : ℕ) (ht : (n:ℝ)*t = L) (k : ℕ) :
    Rate k (fun h s => raw hn hR C L h (s • x) -
      bandTrace (moving hn hR x h s) C h (travel (moving hn hR x h s) H.away h δ t ^ n)) := by
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨B,hB⟩ := C.band.compact.isCompact.bddAbove
  have hb (r) (hr : C.band.weight r ≠ 0) : r ≤ B := hB (subset_tsupport _ hr)
  obtain ⟨M,hM,he⟩ := rapid_local H.away hδ (k+2)
  have hz : Tendsto (fun h : ℝ => M*h^(k+2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => M * h ^ (k+2)) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  refine ⟨B^2 * M * 3^n * (chiBound C).choose / σ,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,hz.eventually (eventually_lt_nhds zero_lt_one)]
    with h hs hh hu s hS
  change 0 < h at hh
  let K := moving hn hR x h s
  let l := List.replicate n (singleStep t)
  have hv := roll_error (G:=travel K H.away h δ) (show 0 ≤ M*h^(k+2) by positivity) hu.le
    (H.nested_bound K h) (fun t => he K t h hh) l
  rw [show l.length = n from List.length_replicate] at hv
  have hw := bandTrace_bound hh hσ (hs s hS) hb
    (roll K (nested K D h) l - roll K (travel K H.away h δ) l)
  have heq : raw hn hR C L h (s • x) - bandTrace K C h (travel K H.away h δ t ^ n) =
      bandTrace K C h (roll K (nested K D h) l - roll K (travel K H.away h δ) l) := by
    unfold l
    rw [bandTrace_sub K C hh,physical_trace,repeat_roll K (travel K H.away h δ)]
    unfold bandTrace
    rw [H.resolve,repeat_time,ht]
    rfl
  change ‖raw hn hR C L h (s • x) - bandTrace K C h _‖ ≤ _
  rw [heq,Real.rpow_natCast]
  refine hw.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv (chiBound C).choose_spec.1)
      (by positivity : 0 ≤ B^2/(σ*h^2))).trans (le_of_eq ?_)
  rw [pow_add]
  field_simp

theorem rapid (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (H : Surrounds D C) (hδ : 0 < δ) (x : space 6) (L t : ℝ)
    {n : ℕ} (hn' : 4 ≤ n) (ht : (n:ℝ)*t = L) (k : ℕ) :
    Rate k (fun h s =>
      let K := moving hn hR x h s
      raw hn hR C L h (s • x) - Strict.trace (basis K)
        (travel K H.away h δ t ^ n * travel K hc h δ 0)) := by
  have h := (power_rapid hn hR H hδ x L t n ht k).add
    (replacement hn hR hc H.away hδ x t hn' k)
  simpa only [sub_add_sub_cancel] using h

end Polygon.Hexagon.Packet.Spectral.Window

