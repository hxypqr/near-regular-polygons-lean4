import Polygon.OrbitHexWaveSommerfeldFourth
import Polygon.OrbitHexWaveSommerfeldModes

/-! The fourth-power estimate remains uniform for the smooth aperture. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Transfer NormalForm.Cone Tail MeasureTheory Filter

variable {C : Cutoff} (W : Slab) (hc : Away C)

def cap := mass hc * (gate_bound W).choose

lemma cap_nonneg : 0 ≤ cap W hc :=
  mul_nonneg (mass_nonneg hc) (gate_bound W).choose_spec.1

lemma smooth_norm (K : Body) (h t : ℝ) : ‖smooth K W hc h t‖ ≤ cap W hc := by
  let B := (gate_bound W).choose
  have hB (u) : ‖gate W u‖ ≤ B := (gate_bound W).choose_spec.2 _
  apply ContinuousLinearMap.opNorm_le_bound _ (cap_nonneg W hc)
  intro v
  have he : cap W hc * ‖v‖ = (∫ τ, ‖signal hc τ‖) * (B*(2*‖v‖)) := by
    unfold cap mass B
    ring
  rw [he,← integral_mul_const,smooth,filtered_apply]
  refine norm_integral_le_of_norm_le ((signal hc).integrable.norm.mul_const _) ?_
  filter_upwards with τ
  rw [norm_smul,envelope,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hB _) (doubleCos_norm K v _)
    (norm_nonneg _) (gate_bound W).choose_spec.1) (norm_nonneg _)

theorem smooth_fourth {σ : ℝ} (hσ : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K →
      ∀ (h t : ℝ), 0 < h → h ≤ 1 →
      Budget (M/h^2) (fun i => ‖smoothCoeff K W hc h t i‖^4) := by
  obtain ⟨A,hA,ha⟩ := smooth_decay W hc
  refine ⟨(cap W hc ^ 2 + A^2/σ)^2,by positivity,fun K hs h t hh hd => ?_⟩
  apply summation (sq_pos_of_pos hh) _ (fun i => ‖smoothCoeff K W hc h t i‖)
  intro i
  have hu := (scalar_bound (smooth_diagonal K W hc h t) i).trans (smooth_norm W hc K h t)
  have he := ha K h t i hh hd
  have h₂ := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (mul_nonneg hh.le
    (show 0 ≤ speed K i from sqrt_nonneg _))) he 2
  rw [mul_pow,mul_pow,speed,sq_sqrt (eigen_nonneg K i)] at h₂
  have hl := (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (i:ℝ)+1)).trans
    (eigen_linear K i)
  rw [mul_add,mul_one]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) ?_
  rw [le_div_iff₀ hσ]
  calc
    _ = ‖smoothCoeff K W hc h t i‖^2 * (h^2 * (σ * ((i:ℝ)+1))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (sq_nonneg h)) (sq_nonneg _)).trans h₂

end Polygon.Hexagon.Packet.Spectral.Window

