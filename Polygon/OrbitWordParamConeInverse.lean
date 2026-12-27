import Polygon.OrbitWordParamConeConcentration

/-! # Strong inversion of the radial Gaussian averages -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Recovery
open Real Filter Topology MeasureTheory Set Weierstrass

variable {f : ℝ → Ambient} {B δ : ℝ}

lemma even_control (hc : Continuous f) (he : ∀ t, f |t| = f t) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ s, |radial s - radial t| < d → ‖f s - f t‖ ≤ ε := by
  let F (y : ℝ) := f (√(-log y))
  have h : ContinuousAt F (radial t) :=
    hc.continuousAt.comp (continuousAt_id.log (radial_pos t).ne' |>.neg |>.sqrt)
  have hf (s : ℝ) : F (radial s) = f s := by
    unfold F
    rw [radial,log_exp,neg_neg,sqrt_sq_eq_abs,he]
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨min d (1/2),by positivity,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro s hs
  have hv := h (x := radial s) (by rw [Real.dist_eq];exact lt_of_lt_of_le hs (min_le_left _ _))
  rw [hf,hf,dist_eq_norm] at hv
  exact hv.le

lemma weighted_int (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) (t : ℝ) (n : ℕ) :
    Integrable (fun s => bump t n s • f s) := by
  refine ((bump_int t n).mul_const B).mono'
    ((bump_cont _ _).smul hc).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [norm_smul,Real.norm_of_nonneg (bump_pos _ _ _).le]
  exact mul_le_mul_of_nonneg_left (hb _) (bump_pos _ _ _).le

lemma deviation (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) (t : ℝ) (n : ℕ)
    {d ε : ℝ} (hd : 0 < d) (hd' : d < 1) (hε : 0 < ε)
    (hu : ∀ s, |radial s - radial t| < d → ‖f s - f t‖ ≤ ε) :
    ‖(∫ s, bump t n s • f s) - mass t n • f t‖ ≤
      mass t n * ε + (∫ s, radial s) * ((1-d^2)^n * (2*B)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hq : 0 ≤ 1-d^2 := by nlinarith
  have h₁ := (bump_int t n).mul_const ε
  have h₂ := radial_int.mul_const ((1-d^2)^n * (2*B))
  unfold mass
  rw [← integral_smul_const,← integral_sub (weighted_int hc hb _ _) ((bump_int _ _).smul_const _),
    ← integral_mul_const,← integral_mul_const,← integral_add h₁ h₂]
  apply norm_integral_le_of_norm_le (h₁.add h₂)
  filter_upwards with s
  change ‖bump t n s • f s - bump t n s • f t‖ ≤
    bump t n s * ε + radial s * ((1-d^2)^n * (2*B))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (bump_pos _ _ _).le]
  by_cases h : |radial s - radial t| < d
  · have hs := radial_pos s
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hu _ h) (bump_pos _ _ _).le)
      (by positivity)
  have h₃ : peak t s ≤ 1 - d^2 := by
    have h₄ := pow_le_pow_left₀ hd.le (le_of_not_gt h) 2
    rw [sq_abs] at h₄
    exact sub_le_sub_left h₄ _
  refine le_add_of_nonneg_of_le (mul_nonneg (bump_pos _ _ _).le hε.le) ?_
  rw [bump,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (peak_pos _ _).le h₃ n)
      ((norm_sub_le _ _).trans (by linarith [hb s,hb t])) (norm_nonneg _)
      (pow_nonneg hq _)) (radial_pos s).le

theorem inverse (hc : Continuous f) (he : ∀ t, f |t| = f t) (hb : ∀ t, ‖f t‖ ≤ B) (t : ℝ) :
    Tendsto (fun n : ℕ => (mass t n)⁻¹ • ∫ s, bump t n s • f s) atTop (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hd',hu⟩ := even_control hc he t (half_pos hε)
  let q := 1 - d^2
  let r := 1 - d^2/2
  have hq : 0 ≤ q := by unfold q;nlinarith
  have hqr : q < r := by unfold q r;nlinarith
  have hr := hq.trans_lt hqr
  obtain ⟨γ,hγ,hγ'⟩ := mass_lower t hr.le (by unfold r;nlinarith)
  let A : ℝ := (∫ s, radial s) * (2*B)
  have hr0 : Tendsto (fun n : ℕ => A * (q/r)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq hr.le)
        ((div_lt_one hr).mpr hqr)).const_mul A
  filter_upwards [hr0.eventually (eventually_lt_nhds (mul_pos hγ (half_pos hε)))] with n hn
  have hp := mass_pos t n
  have h₀ : (∫ s, radial s) * (q^n * (2*B)) < mass t n * (ε/2) := by
    rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hr _)] at hn
    calc
      _ = A * q^n := by unfold A;ring
      _ < γ * (ε/2) * r^n := hn
      _ = γ * r^n * (ε/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hγ' n) (half_pos hε).le
  rw [dist_eq_norm,show (mass t n)⁻¹ • (∫ s, bump t n s • f s) - f t =
      (mass t n)⁻¹ • ((∫ s, bump t n s • f s) - mass t n • f t) by
       rw [smul_sub,inv_smul_smul₀ hp.ne'],norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_lt_iff₀ hp]
  apply lt_of_le_of_lt (deviation hc hb t n hd hd' (half_pos hε) hu)
  change mass t n * (ε/2) + (∫ s, radial s) * (q^n * (2*B)) < mass t n * ε
  linarith

end Polygon.Hexagon.Packet.Spectral.Recovery
