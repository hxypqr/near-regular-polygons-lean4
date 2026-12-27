import Polygon.OrbitHexWaveGroup

/-! Cosine inversion for the positive-frequency test. The physical time
is s + 2πhτ, so no distributional Fourier transform is needed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Transfer
open scoped ContDiff FourierTransform SchwartzMap

variable {C : Cutoff}

lemma smooth_chi (hc : Away C) : ContDiff ℝ ∞ (C.chi 3) := by
  obtain ⟨δ,hδ,ha⟩ := hc
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · exact (C.smooth _ hx).mul (contDiffAt_id.rpow contDiffAt_const hx.ne')
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ((le_of_not_gt hx).trans_lt hδ)] with y hy
    have hz : C.band.weight y = 0 := by
      by_contra hn
      exact hy.not_ge (ha y hn)
    simp only [Cutoff.chi,hz,zero_mul]

def test (hc : Away C) : 𝓢(ℝ,ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f:=fun x => (C.chi 3 x:ℂ))
    (HasCompactSupport.intro C.band.compact.isCompact fun x hx => by
      simp [Cutoff.chi,image_eq_zero_of_notMem_tsupport hx])
    (Complex.ofRealCLM.contDiff.comp (smooth_chi hc))

def signal (hc : Away C) := 𝓕⁻ (test hc)

lemma signal_transform (hc : Away C) (ρ : ℝ) :
    (∫ τ, signal hc τ * phase (-2*π*τ*ρ)) = ↑(C.chi 3 ρ) := by
  have he := DFunLike.congr_fun (FourierInvPair.fourier_fourierInv_eq (F:=𝓢(ℝ,ℂ)) (test hc)) ρ
  change 𝓕 (signal hc) ρ = _ at he
  rw [SchwartzMap.fourier_coe,Real.fourier_eq'] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with τ
  rw [smul_eq_mul,mul_comm,Real.inner_apply,phase]
  rw [mul_assoc (-2*π)]

lemma transform_signal (hc : Away C) (τ : ℝ) :
    signal hc τ = ∫ ρ : ℝ, phase (2*π*ρ*τ) * ↑(C.chi 3 ρ) := by
  rw [signal,SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  simp only [Real.inner_apply,smul_eq_mul,← mul_assoc]
  rfl

lemma scalar_one (hc : Away C) (s h ξ : ℝ) :
    (∫ τ, signal hc τ * phase (-(s + 2*π*h*τ) * ξ)) =
      ↑(C.chi 3 (h*ξ)) * phase (-s*ξ) := by
  rw [← signal_transform hc,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with τ
  rw [mul_assoc (signal hc τ),← phase_add]
  congr 2
  ring

lemma scalar_integrable (hc : Away C) (s h ξ : ℝ) :
    Integrable (fun τ => signal hc τ * phase (-(s + 2*π*h*τ) * ξ)) := by
  refine (signal hc).integrable.norm.mono' ?_ ?_
  · exact ((signal hc).continuous.mul (by unfold phase;fun_prop)).aestronglyMeasurable
  · filter_upwards with τ
    simp [norm_phase]

theorem scalar_cosine (hc : Away C) (s : ℝ) {h ξ : ℝ} (hh : 0 < h) (hw : 0 ≤ ξ) :
    (∫ τ, signal hc τ * (phase (-(s + 2*π*h*τ) * ξ) + phase ((s + 2*π*h*τ) * ξ))) =
      ↑(C.chi 3 (h*ξ)) * phase (-s*ξ) := by
  have he : C.chi 3 (h * -ξ) = 0 := by
    obtain ⟨δ,hδ,ha⟩ := hc
    have hz : C.band.weight (h * -ξ) = 0 := by
      by_contra hn
      exact (hδ.trans_le (ha _ hn)).not_ge (mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith))
    simp only [Cutoff.chi,hz,zero_mul]
  have hu (τ : ℝ) : signal hc τ * (phase (-(s + 2*π*h*τ) * ξ) + phase ((s + 2*π*h*τ) * ξ)) =
      signal hc τ * phase (-(s + 2*π*h*τ) * ξ) +
        signal hc τ * phase (-(s + 2*π*h*τ) * -ξ) := by
    rw [mul_add,neg_mul_neg]
  simp_rw [hu]
  rw [integral_add (scalar_integrable hc s h ξ) (scalar_integrable hc s h (-ξ)),
    scalar_one,scalar_one,he]
  simp

end Polygon.Hexagon.Packet.Spectral
