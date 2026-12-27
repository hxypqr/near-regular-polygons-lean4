import Polygon.OrbitHexWaveSommerfeldDiagonal

/-! Four slices suffice for an absolute trace bound, uniformly for
all domains with fixed lower spectral slope. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Transfer Tail

def majorant (i : ℕ) := 1 / ((i:ℝ)+1)^2

lemma majorant_pos (i : ℕ) : 0 < majorant i := by unfold majorant; positivity

lemma majorant_sum : Summable majorant := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  simpa only [majorant,Nat.cast_add,Nat.cast_one] using! h

theorem power_decay {C : Cutoff} (hc : Away C) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 4 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Body), σ ≤ spectralSlope K →
      ∀ (h δ s : ℝ) (i : ℕ), 0 < h → 0 < δ →
      ‖coeff K hc h δ s i ^ n‖ ≤ A / h^n * majorant i := by
  obtain ⟨M,hM,hm⟩ := coeff_decay hc
  refine ⟨(M / √σ)^n,by positivity,fun K hs h δ s i hh hd => ?_⟩
  have hb : √σ * √((i:ℝ)+1) ≤ speed K i := by
    rw [← sqrt_mul hσ.le]
    exact sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hs (by positivity)).trans (eigen_linear K i))
  let z := ‖coeff K hc h δ s i‖
  have hp : 0 ≤ z := norm_nonneg _
  have hu : z * h * √((i:ℝ)+1) ≤ M / √σ := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = z * (h * (√σ * √((i:ℝ)+1))) := by ring
      _ ≤ z * (h * speed K i) := by gcongr
      _ ≤ M := hm K h δ s i hh hd
  have hz := pow_le_pow_left₀ (by positivity) hu n
  rw [mul_pow,mul_pow] at hz
  have hl : ((i:ℝ)+1)^2 ≤ (√((i:ℝ)+1))^n := by
    refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ √((i:ℝ)+1) by
      rw [Real.one_le_sqrt]; simp) hn)
    rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt (by positivity)]
  rw [norm_pow,majorant,mul_one_div,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  change z^n * _ * _ ≤ _
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hz

theorem absolute {C : Cutoff} (hc : Away C) (K : Body) {h δ : ℝ} (hh : 0 < h) (hd : 0 < δ)
    (s : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    Summable (fun i => ‖coeff K hc h δ s i ^ n‖) := by
  obtain ⟨A,_,ha⟩ := power_decay hc (spectralSlope_pos K) hn
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ha K le_rfl h δ s i hh hd)
    (majorant_sum.mul_left (A / h^n))

end Polygon.Hexagon.Packet.Spectral.Window

