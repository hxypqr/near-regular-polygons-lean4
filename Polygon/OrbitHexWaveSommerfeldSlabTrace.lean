import Polygon.OrbitHexWaveSommerfeldPowerSlab

/-! All-orders trace approximation by positive-centred smooth apertures. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Transfer NormalForm.Cone Tail OrbitMark

variable {C D : Cutoff} {W : Slab} {B : Body} {t : ℝ}

theorem smooth_abs (K : Body) (hd : Away D) {h : ℝ} {n : ℕ} (hn : 4 ≤ n)
    {M : ℝ} (hm : Budget M (fun i => ‖smoothCoeff K W hd h t i‖^4)) :
    Budget ((cap W hd)^(n-4) * M) (fun i => ‖smoothCoeff K W hd h t i ^ n‖) := by
  refine (hm.mul (pow_nonneg (cap_nonneg W hd) _)).mono (fun _ => norm_nonneg _) ?_
  intro i
  have hu := (scalar_bound (smooth_diagonal K W hd h t) i).trans (smooth_norm W hd K h t)
  rw [norm_pow,← Nat.sub_add_cancel hn,pow_add,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)

theorem slab_replacement (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (hd : Away D) (ht' : W.Captures t) (x : space 6)
    {n : ℕ} (hn' : 4 ≤ n) (k : ℕ) :
    Rate k (fun h s =>
      let K := moving hn hR x h s
      let T := smooth K W hd h t ^ n
      bandTrace K C h (T * U K t) - Strict.trace (basis K) (T * smooth K W hc h t)) := by
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨A,hA,ha⟩ := smooth_fourth W hd hσ
  obtain ⟨M,hM,hm⟩ := rapid_smooth ht' hc (k+2)
  refine ⟨M*(cap W hd)^(n-4)*A,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh h₁ s hS
  change 0 < h at hh
  let K := moving hn hR x h s
  have he := hm K h hh
  have hdg (i : ℕ) : (U K t * band K C h) (basis K i) =
      (bandCoeff K C h i * frequency K t i) • basis K i := by
    change U K t (band K C h (basis K i)) = _
    rw [band_basis,map_smul,U_basis,smul_smul]
  have hu := smooth_abs K hd hn' (ha K (hs s hS) h t hh h₁.le)
  dsimp only [bandTrace]
  rw [mul_assoc (smooth K W hd h t ^ n)]
  refine (trace_gap hdg (smooth_diagonal K W hc h t) (smooth_power K W hd h t n) hu.1).trans ?_
  refine (mul_le_mul he hu.2 (tsum_nonneg fun _ => norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_natCast,pow_add]
  field_simp

theorem slab_rapid (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (H : Surrounds D C) (ht' : W.Captures t) (x : space 6) (L : ℝ)
    {n : ℕ} (hn' : 4 ≤ n) (ht : (n:ℝ)*t + t = L) (k : ℕ) :
    Rate k (fun h s =>
      let K := moving hn hR x h s
      raw hn hR C L h (s • x) - Strict.trace (basis K)
        (smooth K W H.away h t ^ n * smooth K W hc h t)) := by
  have h := (slab_power hn hR H x L t ht' n ht k).add
    (slab_replacement hn hR hc H.away ht' x hn' k)
  simpa only [sub_add_sub_cancel] using h

end Polygon.Hexagon.Packet.Spectral.Window


