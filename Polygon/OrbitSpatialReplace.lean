import Polygon.OrbitHexWaveSommerfeldSlabTrace
import Polygon.OrbitSpatialPower

/-! # Approximation by a positive-time product for arbitrary circuit order -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {W : Slab}

variable {t : ℝ}

theorem slab_replacement (hn : 3 ≤ N) (hR : Regular N R)
    (hc : Away C) (hd : Away D) (ht' : W.Captures t) (x : space N)
    {n : ℕ} (hn' : 4 ≤ n) (k : ℕ) :
    Rate k (fun h s =>
      let K := domain hn hR x h s
      let T := smooth K W hd h t ^ n
      bandTrace K C h (T * Spectral.U K t) - Strict.trace (basis K) (T * smooth K W hc h t)) := by
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨A,hA,ha⟩ := smooth_fourth W hd hσ
  obtain ⟨M,hM,hm⟩ := rapid_smooth ht' hc (k+2)
  refine ⟨M*(cap W hd)^(n-4)*A,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh h₁ s hS
  change 0 < h at hh
  let K := domain hn hR x h s
  have he := hm K h hh
  have hdg (i : ℕ) : (Spectral.U K t * band K C h) (basis K i) =
      (bandCoeff K C h i * Spectral.frequency K t i) • basis K i := by
    change Spectral.U K t (band K C h (basis K i)) = _
    rw [band_basis,map_smul,U_basis,smul_smul]
  have hu := smooth_abs K hd hn' (ha K (hs s hS) h t hh h₁.le)
  dsimp only [bandTrace]
  rw [mul_assoc (smooth K W hd h t ^ n)]
  refine (trace_gap hdg (smooth_diagonal K W hc h t) (Window.smooth_power K W hd h t n) hu.1).trans ?_
  refine (mul_le_mul he hu.2 (tsum_nonneg fun _ => norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_natCast,pow_add]
  field_simp

theorem slab_rapid (hn : 3 ≤ N) (hR : Regular N R)
    (hc : Away C) (H : Surrounds D C) (ht' : W.Captures t) (x : space N) (L : ℝ)
    {n : ℕ} (hn' : 4 ≤ n) (ht : (n:ℝ)*t + t = L) (k : ℕ) :
    Rate k (fun h s =>
      let K := domain hn hR x h s
      bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) - Strict.trace (basis K)
        (smooth K W H.away h t ^ n * smooth K W hc h t)) := by
  have h := (equal_intervals hn hR H x L t ht' n ht k).add
    (slab_replacement hn hR hc H.away ht' x hn' k)
  simpa only [sub_add_sub_cancel] using h

end Polygon.Transfer.NormalForm.Sectors
