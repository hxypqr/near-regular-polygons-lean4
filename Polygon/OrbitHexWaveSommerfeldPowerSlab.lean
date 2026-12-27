import Polygon.OrbitHexWaveSommerfeldBudget
import Polygon.OrbitHexWavePatchHalf

/-! Smooth short-time slices before replacing the final test. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Transfer NormalForm.Cone Tail OrbitMark Charts

variable {C D : Cutoff} {W : Slab} {B : Body}

theorem slab_power (hn : 3 ≤ 6) (hR : Regular 6 B)
    (H : Surrounds D C) (x : space 6) (L t : ℝ) (ht' : W.Captures t)
    (n : ℕ) (ht : (n:ℝ)*t + t = L) (k : ℕ) :
    Rate k (fun h s => raw hn hR C L h (s • x) -
      bandTrace (moving hn hR x h s) C h (smooth (moving hn hR x h s) W H.away h t ^ n * U (moving hn hR x h s) t)) := by
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨B,hB⟩ := C.band.compact.isCompact.bddAbove
  have hb (r) (hr : C.band.weight r ≠ 0) : r ≤ B := hB (subset_tsupport _ hr)
  obtain ⟨M,hM,he⟩ := rapid_smooth ht' H.away (k+2)
  have hz : Tendsto (fun h : ℝ => M*h^(k+2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => M * h ^ (k+2)) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  refine ⟨B^2 * M * 3^n * (chiBound C).choose / σ,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,hz.eventually (eventually_lt_nhds zero_lt_one)]
    with h hs hh hu s hS
  change 0 < h at hh
  let K := moving hn hR x h s
  let l := List.replicate n (singleStep t)
  let F := roll K (nested K D h) l
  let G := smooth K W H.away h t ^ n
  have hv : ‖F-G‖ ≤ M*h^(k+2)*3^n := by
    unfold F G l
    rw [repeat_roll]
    exact power_estimate (by positivity) hu.le (H.nested_bound K h t) (he K h hh) n
  have hp : ‖F * U K t - G * U K t‖ ≤ M*h^(k+2)*3^n := by
    rw [← sub_mul]
    exact (norm_mul_le (F-G) (U K t)).trans ((mul_le_of_le_one_right (norm_nonneg (F-G)) (U_bound K t)).trans hv)
  have hw := bandTrace_bound hh hσ (hs s hS) hb
    (F * U K t - G * U K t)
  have heq : raw hn hR C L h (s • x) - bandTrace K C h (smooth K W H.away h t ^ n * U K t) =
      bandTrace K C h (F * U K t - G * U K t) := by
    unfold F G l
    rw [bandTrace_sub K C hh,physical_trace]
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

end Polygon.Hexagon.Packet.Spectral.Window

