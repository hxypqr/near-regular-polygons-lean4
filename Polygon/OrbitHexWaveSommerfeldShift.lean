import Polygon.OrbitHexWaveSommerfeldTraceGap
import Polygon.OrbitHexWavePatchPower

/-! Replacing the final global spectral band by a positive-time local
window. The trace error decays faster than every power of the scale. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Transfer Tail OrbitMark

variable {C D : Cutoff} {δ : ℝ} {B : Body}

theorem shifted_replacement (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (hd : Away D) (hδ : 0 < δ) (x : space 6) (t : ℝ)
    {n : ℕ} (hn' : 4 ≤ n) (k : ℕ) :
    Rate k (fun h s =>
      let K := moving hn hR x h s
      let T := travel K hd h δ t ^ n
      bandTrace K C h (T * U K t) - Strict.trace (basis K) (T * travel K hc h δ t)) := by
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨A,hA,ha⟩ := power_decay hd hσ hn'
  obtain ⟨M,hM,hm⟩ := rapid_local hc hδ (k+n)
  refine ⟨M*A*(∑' i,majorant i),?_⟩
  filter_upwards [hK,self_mem_nhdsWithin] with h hs hh s hS
  change 0 < h at hh
  let K := moving hn hR x h s
  have he := hm K t h hh
  have hdg (i : ℕ) : (U K t * band K C h) (basis K i) =
      (bandCoeff K C h i * frequency K t i) • basis K i := by
    change U K t (band K C h (basis K i)) = _
    rw [band_basis,map_smul,U_basis,smul_smul]
  have hu := absolute hd K hh hδ t hn'
  have hl := hu.tsum_le_tsum (fun i => ha K (hs s hS) h δ t i hh hδ)
    (majorant_sum.mul_left (A/h^n))
  rw [tsum_mul_left] at hl
  dsimp only [bandTrace]
  rw [mul_assoc (travel K hd h δ t ^ n)]
  refine (trace_gap hdg (diagonal K hc h δ t) (power K hd h δ t n) hu).trans ?_
  refine (mul_le_mul he hl (tsum_nonneg fun _ => norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_natCast,pow_add]
  field_simp

open Charts

theorem shifted_power (hn : 3 ≤ 6) (hR : Regular 6 B)
    (H : Surrounds D C) (hδ : 0 < δ) (x : space 6) (L t : ℝ)
    (n : ℕ) (ht : (n:ℝ)*t + t = L) (k : ℕ) :
    Rate k (fun h s => raw hn hR C L h (s • x) -
      bandTrace (moving hn hR x h s) C h (travel (moving hn hR x h s) H.away h δ t ^ n * U (moving hn hR x h s) t)) := by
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
  let F := roll K (nested K D h) l
  let G := roll K (travel K H.away h δ) l
  have hp : ‖F * U K t - G * U K t‖ ≤ M*h^(k+2)*3^n := by
    rw [← sub_mul]
    exact (norm_mul_le (F-G) (U K t)).trans ((mul_le_of_le_one_right (norm_nonneg (F-G)) (U_bound K t)).trans hv)
  have hw := bandTrace_bound hh hσ (hs s hS) hb
    (F * U K t - G * U K t)
  have heq : raw hn hR C L h (s • x) - bandTrace K C h (travel K H.away h δ t ^ n * U K t) =
      bandTrace K C h (F * U K t - G * U K t) := by
    unfold F G l
    rw [bandTrace_sub K C hh,physical_trace,repeat_roll K (travel K H.away h δ)]
    unfold bandTrace
    rw [mul_assoc (roll K (nested K D h) _),← band_commute K C h t,
      ← mul_assoc (roll K (nested K D h) _),H.resolve,mul_assoc (U K (time _)),
      band_commute K C h t,← mul_assoc (U K (time _)),
      group,repeat_time,ht]
    rfl
  change ‖raw hn hR C L h (s • x) - bandTrace K C h _‖ ≤ _
  rw [heq,Real.rpow_natCast]
  refine hw.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (chiBound C).choose_spec.1)
      (by positivity : 0 ≤ B^2/(σ*h^2))).trans (le_of_eq ?_)
  rw [pow_add]
  field_simp

theorem shifted_rapid (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (H : Surrounds D C) (hδ : 0 < δ) (x : space 6) (L t : ℝ)
    {n : ℕ} (hn' : 4 ≤ n) (ht : (n:ℝ)*t + t = L) (k : ℕ) :
    Rate k (fun h s =>
      let K := moving hn hR x h s
      raw hn hR C L h (s • x) - Strict.trace (basis K)
        (travel K H.away h δ t ^ n * travel K hc h δ t)) := by
  have h := (shifted_power hn hR H hδ x L t n ht k).add
    (shifted_replacement hn hR hc H.away hδ x t hn' k)
  simpa only [sub_add_sub_cancel] using h

end Polygon.Hexagon.Packet.Spectral.Window


