import Polygon.OrbitHexWaveSommerfeldSmoothPhase
import Polygon.OrbitHexWaveSommerfeldMassOperator

/-! Diagonal formula and uniform mode estimates for local windows. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real MeasureTheory Transfer Tail NormalForm.Cone
open scoped InnerProductSpace

variable {C : Cutoff}

def smoothCoeff (K : Body) (W : Slab) (hc : Away C) (h s : ℝ) (i : ℕ) : ℂ :=
  single W hc h s (speed K i) + single W hc h s (-speed K i)

lemma single_int (W : Slab) (hc : Away C) (s h ξ : ℝ) :
    Integrable (fun τ => envelope W hc h s τ * phase (-(s+2*π*h*τ)*ξ)) := by
  have hi := envelope_integrable W hc h s
  exact hi.norm.mono' (hi.aestronglyMeasurable.mul
    (show Continuous (fun τ => phase (-(s+2*π*h*τ)*ξ)) by
      unfold phase; fun_prop).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ => by rw [norm_mul,norm_phase,mul_one])

lemma smooth_diagonal (K : Body) (W : Slab) (hc : Away C) (h s : ℝ) (i : ℕ) :
    smooth K W hc h s (basis K i) = smoothCoeff K W hc h s i • basis K i := by
  let v := basis K i
  let ξ := speed K i
  let g (τ : ℝ) := envelope W hc h s τ * phase (-(s + 2*π*h*τ) * ξ) +
    envelope W hc h s τ * phase (-(s + 2*π*h*τ) * -ξ)
  have hg : Integrable g :=
    (single_int W hc s h ξ).add (single_int W hc s h (-ξ))
  let L : ℂ →L[ℂ] Mass K := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hL (z : ℂ) : L z = z • v := rfl
  have he (τ : ℝ) : envelope W hc h s τ • doubleCos K (s+2*π*h*τ) v = L (g τ) := by
    rw [doubleCos,_root_.add_apply,hL]
    simp only [v,U_basis,frequency,neg_neg,← add_smul,smul_smul,g,ξ,neg_mul_neg,mul_add]
  change smooth K W hc h s v = _
  rw [smooth,filtered_apply]
  simp_rw [he]
  rw [L.integral_comp_comm hg,hL]
  unfold g
  rw [integral_add (single_int W hc s h ξ)
    (single_int W hc s h (-ξ))]
  rfl

lemma smooth_power (K : Body) (W : Slab) (hc : Away C) (h s : ℝ) (n i : ℕ) :
    (smooth K W hc h s ^ n) (basis K i) = smoothCoeff K W hc h s i ^ n • basis K i := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change smooth K W hc h s ((smooth K W hc h s ^ n) (basis K i)) = _
    rw [ih,map_smul,smooth_diagonal,smul_smul]

theorem smooth_decay (W : Slab) (hc : Away C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h s : ℝ) (i : ℕ), 0 < h → h ≤ 1 →
      ‖smoothCoeff K W hc h s i‖ * (h * speed K i) ≤ M := by
  obtain ⟨M,hM,hm⟩ := single_decay W hc
  refine ⟨M+M,by positivity,fun K h s i hh hd => ?_⟩
  have hs : 0 ≤ speed K i := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (mul_nonneg hh.le hs)).trans ?_
  rw [add_mul]
  have hp := hm s h (speed K i) hh hd
  have hn := hm s h (-speed K i) hh hd
  rw [abs_of_nonneg hs] at hp
  rw [abs_neg,abs_of_nonneg hs] at hn
  exact add_le_add hp hn

end Polygon.Hexagon.Packet.Spectral.Window

