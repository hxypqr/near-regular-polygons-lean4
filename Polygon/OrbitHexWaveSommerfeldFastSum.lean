import Polygon.OrbitHexWaveSommerfeldFastModes

/-! The two-dimensional eigenvalue lower bound turns uniform rescaled
fourth-order decay into an absolute trace bound. Interpolation against
eighth-order decay upgrades a rapid operator error to a rapid trace error. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail Transfer NormalForm.Cone

variable {h σ : ℝ} {K : Body} {C : Cutoff}

lemma density_sum (hr : 0 < h) (D : ℝ) (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (hf : ∀ i, f i * (1+h*((i:ℝ)+1))^2 ≤ D) : Budget (D/h) f := by
  have hs := summation hr (√D) (fun i => √(√(f i))) (fun i => by
    rw [sq_sqrt (sqrt_nonneg _)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (hp _)]
    exact hf i)
  have hD := (mul_nonneg (hp 0) (sq_nonneg _)).trans (hf 0)
  have he (i : ℕ) : (√(√(f i))) ^ 4 = f i := by
    rw [show (4:ℕ) = 2 * 2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (hp _)]
  simp_rw [he,sq_sqrt hD] at hs
  exact hs

lemma summation_fast (hσ : 0 < σ) (hK : σ ≤ spectralSlope K) (hh : 0 < h)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {A B : ℝ} (ha : ∀ i, f i ≤ A)
    (hb : ∀ i, f i * (h * speed K i)^4 ≤ B) :
    Budget (2*(A+B/σ^2)/h^2) f := by
  apply density_sum (sq_pos_of_pos hh) _ _ hf
  intro i
  have hs : h^2 * ((i:ℝ)+1) * σ ≤ (h * speed K i)^2 := by
    rw [mul_pow,speed,sq_sqrt (eigen_nonneg K i),mul_assoc,mul_comm _ σ]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hK
      (by positivity : 0 ≤ (i:ℝ)+1)).trans (eigen_linear K i)) (sq_nonneg _)
  have hu : f i * (h^2 * ((i:ℝ)+1))^2 ≤ B/σ^2 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (hf i)).trans ?_
    rw [← pow_mul]
    exact hb i
  refine le_trans (mul_le_mul_of_nonneg_left
    (show (1 + h^2*((i:ℝ)+1))^2 ≤ 2*(1+(h^2*((i:ℝ)+1))^2) from by
      nlinarith [sq_nonneg (1-h^2*((i:ℝ)+1))]) (hf i)) ?_
  rw [mul_left_comm,mul_add,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha i) hu) (by norm_num)

lemma summation_error (hσ : 0 < σ) (hK : σ ≤ spectralSlope K) (hh : 0 < h)
    (q : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i, f i ≤ A * h^((q+2)*2)) (hu : h ≤ 1)
    (hb : ∀ i, f i * (h * speed K i)^8 ≤ B) :
    Budget (2*(A+√(A*B)/σ^2)*h^q) f := by
  have h₁ (i) : f i ≤ A * h^(q+2) :=
    (ha i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh.le hu (by omega : q+2 ≤ (q+2)*2)) hA)
  have h₂ (i) : f i * (h * speed K i)^4 ≤ √(A*B) * h^(q+2) := by
    have hp := mul_le_mul (ha i) (hb i) (mul_nonneg (hf i) (by positivity)) (by positivity)
    rw [pow_mul,mul_right_comm A] at hp
    rw [← sqrt_sq (show 0 ≤ h^(q+2) by positivity),← sqrt_mul' _ (sq_nonneg _)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,← pow_mul,sq (f i),mul_assoc]
    exact hp
  have hs := summation_fast hσ hK hh f hf h₁ h₂
  convert hs using 1
  field_simp
  ring

theorem smooth_absolute (W : Slab) (hc : Away C) (hσ : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K →
      ∀ (h t : ℝ), 0 < h → h ≤ 1 →
      Budget (M/h^2) (fun i => ‖smoothCoeff K W hc h t i‖) := by
  obtain ⟨A,hA,ha⟩ := smooth_rapid W hc 4
  have hp := cap_nonneg W hc
  exact ⟨2*(cap W hc+A/σ^2),by positivity,fun K hs h t hh hu =>
    summation_fast hσ hs hh _ (fun _ => norm_nonneg _) (scalar_cap W hc K h t)
      (fun i => ha K h t i hh hu)⟩

end Polygon.Hexagon.Packet.Spectral.Window

