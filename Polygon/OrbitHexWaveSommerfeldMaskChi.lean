import Polygon.OrbitHexWaveSommerfeldMaskScalar

/-! Both Fourier signs in the two adjoint actions. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter Real
open Transfer NormalForm.Cone
open scoped InnerProductSpace ComplexConjugate
variable {K : Body} {W : Slab} {C : Cutoff} {h t δ M : ℝ} {T : Plane → Plane}

open Region

theorem chi_left (hh : 0 < h) (hd : δ ∈ Ioo 0 π) (hT : Measurable T) (v : Ambient)
    (x : Plane) (ha : ∀ p : ℝ, C.chi 3 p ≠ 0 →
      ‖∫ y in interior K.pts, (W.test h p t).weakKernel δ (T x) (T y) * v y‖ ≤ M) :
    ‖∫ y in interior K.pts, waveKernel W C h t δ T x y * v y‖ ≤ chiCost C / h * M := by
  refine chi_integral hh v (fun y p => (W.test h p t).weakKernel δ (T x) (T y))
    (waveDensity_meas W C h t hd hT measurable_const measurable_fst measurable_snd) ?_ ha
  obtain ⟨F,hF,hb⟩ := waveDensity_bound W C h t (sub_pos.mpr hd.2)
  exact ⟨F,hF,fun y p => hb δ hd le_rfl T x y p⟩

theorem chi_right (hh : 0 < h) (hd : δ ∈ Ioo 0 π) (hT : Measurable T) (v : Ambient)
    (y : Plane) (ha : ∀ p : ℝ, C.chi 3 p ≠ 0 →
      ‖∫ x in interior K.pts, conj ((W.test h p t).weakKernel δ (T x) (T y)) * v x‖ ≤ M) :
    ‖∫ x in interior K.pts, conj (waveKernel W C h t δ T x y) * v x‖ ≤ chiCost C / h * M := by
  let J := fun x p => conj ((W.test h p t).weakKernel δ (T x) (T y))
  have he (x : Plane) (p : ℝ) :
      (C.chi 3 p:ℂ) * J x p = conj (waveDensity W C h t δ T x y p) := by
    simp only [J,waveDensity,map_mul,Complex.conj_ofReal]
  have hw (x : Plane) : conj (waveKernel W C h t δ T x y) =
      (2*π*h)⁻¹ • ∫ p, (C.chi 3 p:ℂ) * J x p := by
    simp_rw [he]
    rw [waveKernel,Complex.real_smul,map_mul,Complex.conj_ofReal,integral_conj,Complex.real_smul]
  simp_rw [hw]
  refine chi_integral hh v J ?_ ?_ ha
  · simp_rw [he]
    exact continuous_star.measurable.comp
      (waveDensity_meas W C h t hd hT measurable_fst measurable_const measurable_snd)
  obtain ⟨F,hF,hb⟩ := waveDensity_bound W C h t (sub_pos.mpr hd.2)
  refine ⟨F,hF,fun x p => ?_⟩
  rw [he,RCLike.norm_conj]
  exact hb δ hd le_rfl T x y p

end Polygon.Hexagon.Packet.Spectral.Window

