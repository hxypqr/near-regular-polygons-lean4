import Polygon.OrbitHexWaveSommerfeldDecay

/-! Diagonal formula and uniform mode estimates for local windows. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real MeasureTheory Transfer Tail
open scoped InnerProductSpace

variable {C : Cutoff}

def coeff (K : Body) (hc : Away C) (h δ s : ℝ) (i : ℕ) : ℂ :=
  term hc s h δ (speed K i) + term hc s h δ (-speed K i)

lemma diagonal (K : Body) (hc : Away C) (h δ s : ℝ) (i : ℕ) :
    travel K hc h δ s (basis K i) = coeff K hc h δ s i • basis K i := by
  let v := basis K i
  let ξ := speed K i
  let g (τ : ℝ) := signal hc τ * phase (-(s + 2*π*h*τ) * ξ) +
    signal hc τ * phase (-(s + 2*π*h*τ) * -ξ)
  have hg : Integrable g :=
    (scalar_integrable hc s h ξ).add (scalar_integrable hc s h (-ξ))
  let L : ℂ →L[ℂ] Mass K := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hL (z : ℂ) : L z = z • v := rfl
  have he (τ : ℝ) : density K hc s h v τ = L (g τ) := by
    rw [density,doubleCos,_root_.add_apply,hL]
    simp only [v,U_basis,frequency,neg_neg,← add_smul,smul_smul,g,ξ,neg_mul_neg,mul_add]
  change superposition K hc s h (near h δ) v = _
  rw [superposition_apply]
  simp_rw [he]
  rw [L.integral_comp_comm hg.integrableOn,hL]
  unfold g
  rw [integral_add (scalar_integrable hc s h ξ).integrableOn
    (scalar_integrable hc s h (-ξ)).integrableOn]
  rfl

lemma power (K : Body) (hc : Away C) (h δ s : ℝ) (n i : ℕ) :
    (travel K hc h δ s ^ n) (basis K i) = coeff K hc h δ s i ^ n • basis K i := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change travel K hc h δ s ((travel K hc h δ s ^ n) (basis K i)) = _
    rw [ih,map_smul,diagonal,smul_smul]

theorem coeff_decay (hc : Away C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h δ s : ℝ) (i : ℕ), 0 < h → 0 < δ →
      ‖coeff K hc h δ s i‖ * (h * speed K i) ≤ M := by
  obtain ⟨M,hM,hm⟩ := term_decay hc
  refine ⟨M+M,by positivity,fun K h δ s i hh hd => ?_⟩
  have hs : 0 ≤ speed K i := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (mul_nonneg hh.le hs)).trans ?_
  rw [add_mul]
  have hp := hm s h δ (speed K i) hh hd
  have hn := hm s h δ (-speed K i) hh hd
  rw [abs_of_nonneg hs] at hp
  rw [abs_neg,abs_of_nonneg hs] at hn
  exact add_le_add hp hn

end Polygon.Hexagon.Packet.Spectral.Window

