import Polygon.OrbitHexWaveSommerfeldSpatialDensity

/-! Turn frequency-by-frequency estimates for the unintegrated kernel
into a bound for each row, with the exact h-loss. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter Real
open Transfer NormalForm.Cone
open scoped InnerProductSpace ComplexConjugate
variable {K : Body} {W : Slab} {C : Cutoff} {h t δ M : ℝ} {T : Plane → Plane}

def chiCost (C : Cutoff) : ℝ := (∫ p, ‖C.chi 3 p‖)/(2*π)

lemma chiCost_nonneg (C : Cutoff) : 0 ≤ chiCost C :=
  div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)

theorem chi_integral (hh : 0 < h) (v : Ambient) (J : Plane → ℝ → ℂ)
    (hj : Measurable (fun z : Plane × ℝ => (C.chi 3 z.2:ℂ) * J z.1 z.2))
    (hb : ∃ F : ℝ → ℝ, Integrable F ∧ ∀ y p, ‖(C.chi 3 p:ℂ) * J y p‖ ≤ F p)
    (ha : ∀ p : ℝ, C.chi 3 p ≠ 0 → ‖∫ y in interior K.pts, J y p * v y‖ ≤ M) :
    ‖∫ y in interior K.pts, ((2*π*h)⁻¹ • ∫ p, (C.chi 3 p:ℂ) * J y p) * v y‖ ≤
      chiCost C / h * M := by
  have hv : IntegrableOn (⇑v) (interior K.pts) :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).integrableOn_isCompact K.compact
      |>.mono_set interior_subset
  obtain ⟨F,hF,hb⟩ := hb
  have hi : Integrable (fun z : Plane × ℝ => (C.chi 3 z.2:ℂ)*J z.1 z.2*v z.1)
      ((volume.restrict (interior K.pts)).prod volume) := by
    refine (hv.norm.mul_prod hF).mono'
      (hj.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [norm_mul _ (v _),mul_comm ‖v _‖]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  have hs : Integrable (C.chi 3) := (Region.density_chi_cont C).integrable_of_hasCompactSupport
    C.band.compact.mul_right
  simp_rw [smul_mul_assoc,← integral_mul_const]
  rw [integral_smul,integral_integral_swap hi,norm_smul,Real.norm_of_nonneg (by positivity)]
  simp_rw [mul_assoc (↑(C.chi 3 _):ℂ),integral_const_mul]
  have he : ‖∫ p, (C.chi 3 p:ℂ) * ∫ y in interior K.pts, J y p * v y‖ ≤
      ∫ p, ‖C.chi 3 p‖ * M := by
    refine norm_integral_le_of_norm_le (hs.norm.mul_const M) ?_
    filter_upwards with p
    rw [norm_mul,Complex.norm_real]
    by_cases hh' : C.chi 3 p = 0
    · simp [hh']
    exact mul_le_mul_of_nonneg_left (ha p hh') (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq ?_)
  rw [integral_mul_const,chiCost]
  ring

end Polygon.Hexagon.Packet.Spectral.Window

