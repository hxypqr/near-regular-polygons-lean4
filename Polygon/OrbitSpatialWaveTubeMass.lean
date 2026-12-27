import Polygon.OrbitHexWaveSommerfeldMovingSynthesis

/-! # Absolute Fourier mass of the compact seed -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {r h : ℝ}

lemma translate_dilate_real (F : Plane → ℝ) (x : Plane) {d : ℝ} (hd : 0 < d) :
    (∫ z, F z) = d^2 * ∫ u, F (x + d • u) := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun u => F (x+u)) d
    (hR:=hd.le),integral_add_left_eq_self]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'),one_mul]

theorem seed_mass (hr : 0 < r) (g : 𝓢(Plane,ℂ)) (hh : 0 < h) (x ξ : Plane) :
    (∫ ζ, ‖(seed hr g hh x ξ).F ζ‖) ≤ (∫ η, ‖(𝓕 g : 𝓢(Plane,ℂ)) η‖) * (√h)⁻¹ := by
  have hs := Real.sqrt_pos.mpr hh
  rw [translate_dilate_real _ (carrier h ξ) (inv_pos.mpr hs)]
  calc
    _ ≤ (√h)⁻¹^2 * ∫ η, √h * ‖(𝓕 g : 𝓢(Plane,ℂ)) η‖ := by
      refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
        (Eventually.of_forall fun _ => norm_nonneg _) (((𝓕 g : 𝓢(Plane,ℂ)).integrable.norm).const_mul _)
        ?_) (by positivity)
      filter_upwards with η
      simp only [seed,spectrum,relative,add_sub_cancel_left,smul_inv_smul₀ hs.ne',
        norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_left (by positivity) (mask_norm _ _ _)
    _ = _ := by rw [integral_const_mul]; field_simp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
