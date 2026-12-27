import Polygon.OrbitHexWaveSommerfeldTestOperator
import Polygon.OrbitHexWaveSommerfeldBandIntegral

/-! A genuine band-limited slab is represented by an integral over
positive frequencies of explicit weak sector kernels. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone Tail Window CornerRate

variable {C : Cutoff} {δ r : ℝ} (S : Region)
    {m : FilterMask} {c : Plane} {T : Plane → Plane}

def weakBand (W : Slab) (C : Cutoff) (h t δ : ℝ) (T : Plane → Plane)
    (m : FilterMask) (v g : Ambient) (p : ℝ) : ℂ :=
  (C.chi 3 p : ℂ) * (W.test h p t).pair δ T (m.multiplier v) g

theorem weak_band (hd : δ ∈ Ioo 0 π)
    (hT : MeasurePreserving T volume volume)
    (hk : ∀ a x y, S.kernel a x y = Sector.kernel δ a (T x) (T y))
    (hm : m.InBall c r) (hr : 0 < r) (W : Slab) (hc : Away C)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (v g : Ambient) (hg : Integrable g volume) :
    Integrable (weakBand W C h t δ T m v g) ∧
    observer g (S.smoothWindow hm hr W hc h t v) =
      (2*π*h)⁻¹ • ∫ p, weakBand W C h t δ T m v g p := by
  let F (u : ℝ) := observer g (S.wave m u v)
  have hf : Continuous F := (observer g).continuous.comp (S.wave_strong hm hr v)
  have he : weakBand W C h t δ T m v g = piece W C h t F := by
    ext1 p
    rw [weakBand,← S.weak_pair hd hT hk hm hr v g hg]
    rfl
  rw [he]
  obtain ⟨hi,hb⟩ := band_integral W hc hh t hf
  refine ⟨hi,?_⟩
  rw [smoothWindow,filtered_apply,← (observer g).integral_comp_comm
    (S.filtered_integrable hm hr (envelope_integrable W hc h t) h t v),← hb]
  apply integral_congr_ae
  filter_upwards with τ
  rw [map_smul,smul_eq_mul]

end Polygon.Hexagon.Packet.Spectral.Region

