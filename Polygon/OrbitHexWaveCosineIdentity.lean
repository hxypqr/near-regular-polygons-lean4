import Polygon.OrbitHexWaveCosineStrong

/-! The untruncated cosine integral agrees with the generally
non-smoothing wave group composed with the finite spectral band. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real MeasureTheory Transfer Tail

variable (K : Body) {C : Cutoff}

theorem cosine_inversion (hc : Away C) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    superposition K hc s h Set.univ = U K s * band K C h := by
  apply ext_basis
  intro i
  let v := basis K i
  let ξ := speed K i
  let g (τ : ℝ) := signal hc τ * (phase (-(s + 2*π*h*τ) * ξ) +
    phase ((s + 2*π*h*τ) * ξ))
  have hg : Integrable g := by
    have e : g = fun τ => signal hc τ * phase (-(s + 2*π*h*τ) * ξ) +
        signal hc τ * phase (-(s + 2*π*h*τ) * -ξ) := by
      ext1 τ
      dsimp only [g]
      rw [mul_add,neg_mul_neg]
    rw [e]
    exact (scalar_integrable hc s h ξ).add (scalar_integrable hc s h (-ξ))
  let L : ℂ →L[ℂ] Mass K := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hL (z : ℂ) : L z = z • v := rfl
  have he (τ : ℝ) : density K hc s h v τ = L (g τ) := by
    rw [density,doubleCos,_root_.add_apply,hL]
    simp only [v,U_basis,frequency,neg_neg,← add_smul,smul_smul,g,ξ]
  change superposition K hc s h Set.univ v = U K s (band K C h (basis K i))
  rw [superposition_apply,setIntegral_univ,band_basis,map_smul,U_basis,smul_smul]
  simp_rw [he]
  rw [L.integral_comp_comm hg,hL,show (∫ τ, g τ) = _ from
    scalar_cosine hc s hh (show 0 ≤ ξ from sqrt_nonneg _)]
  rfl

end Polygon.Hexagon.Packet.Spectral
