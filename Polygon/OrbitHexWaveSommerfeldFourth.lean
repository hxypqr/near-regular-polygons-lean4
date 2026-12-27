import Polygon.OrbitHexWaveSommerfeldSquare

/-! The fourth-power cost of an actual slice is O(h⁻²). A telescoping
majorant avoids a separate count of the low and high modes. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Real Filter MeasureTheory Transfer

theorem summation {r : ℝ} (hr : 0 < r) (D : ℝ) (f : ℕ → ℝ)
    (hf : ∀ i, f i ^ 2 * (1+r*((i:ℝ)+1)) ≤ D) :
    Budget (D^2/r) (fun i => f i ^ 4) := by
  let P (i : ℕ) := D^2/r / (1+r*(i:ℝ))
  have hp (i) : 0 ≤ P i := by unfold P; positivity
  have he (i : ℕ) : f i ^ 4 ≤ P i - P (i+1) := by
    have h₀ := hf i
    have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
    have h₂ : f i ^ 4 * ((1+r*(i:ℝ))*(1+r*((i:ℝ)+1))) ≤ D^2 := by
      rw [mul_pow,← pow_mul] at h₁
      refine le_trans ?_ h₁
      rw [sq (1+r*((i:ℝ)+1))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith) (by positivity)) (by positivity)
    have hP : P i - P (i+1) = D^2 / ((1+r*(i:ℝ))*(1+r*((i:ℝ)+1))) := by
      unfold P
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    rw [hP]
    exact (le_div_iff₀ (by positivity)).mpr h₂
  have hs (n : ℕ) : ∑ i ∈ Finset.range n, f i^4 ≤ D^2/r := by
    refine (Finset.sum_le_sum fun i _ => he i).trans ?_
    rw [Finset.sum_range_sub',show P 0 = D^2/r by simp [P]]
    exact sub_le_self _ (hp n)
  have hu := summable_of_sum_range_le (f:=fun i => f i^4) (fun _ => by positivity) hs
  exact ⟨hu,hu.tsum_le_of_sum_range_le hs⟩

variable {C : Cutoff}

def mass (hc : Away C) : ℝ := (∫ τ, ‖signal hc τ‖) * 2

lemma mass_nonneg (hc : Away C) : 0 ≤ mass hc :=
  mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by norm_num)

lemma travel_norm (hc : Away C) (K : Body) (h δ t : ℝ) :
    ‖travel K hc h δ t‖ ≤ mass hc := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mass_nonneg hc)
  intro v
  rw [travel,localCos,superposition_apply]
  refine (norm_integral_le_of_norm_le
    ((signal hc).integrable.norm.integrableOn.mul_const _)
    (Eventually.of_forall (density_norm K hc t h v))).trans ?_
  rw [integral_mul_const,mass,mul_assoc]
  exact mul_le_mul_of_nonneg_right (setIntegral_le_integral (signal hc).integrable.norm
    (Eventually.of_forall fun _ => norm_nonneg _)) (by positivity)

theorem fourth_bound (hc : Away C) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K →
      ∀ (h δ t : ℝ), 0 < h → 0 < δ →
      Budget (M/h^2) (fun i => ‖coeff K hc h δ t i‖^4) := by
  obtain ⟨A,hA,ha⟩ := coeff_decay hc
  refine ⟨(mass hc ^ 2 + A^2/σ)^2,by positivity,fun K hs h δ t hh hd => ?_⟩
  apply summation (sq_pos_of_pos hh) _ (fun i => ‖coeff K hc h δ t i‖)
  intro i
  have hu := (scalar_bound (diagonal K hc h δ t) i).trans (travel_norm hc K h δ t)
  have he := ha K h δ t i hh hd
  have h₂ := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (mul_nonneg hh.le
    (show 0 ≤ speed K i from sqrt_nonneg _))) he 2
  rw [mul_pow,mul_pow,speed,sq_sqrt (eigen_nonneg K i)] at h₂
  have hl := (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (i:ℝ)+1)).trans
    (eigen_linear K i)
  rw [mul_add,mul_one]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) ?_
  rw [le_div_iff₀ hσ]
  calc
    _ = ‖coeff K hc h δ t i‖^2 * (h^2 * (σ * ((i:ℝ)+1))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (sq_nonneg h)) (sq_nonneg _)).trans h₂

end Polygon.Hexagon.Packet.Spectral.Window

