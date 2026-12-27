import Polygon.OrbitHexWaveSommerfeldPiCycle

/-! Absolute Fubini for spatial cycles with arbitrary independent real
frequency parameters. The absolute frequency integral has a spatial
L² product majorant. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open MeasureTheory Filter Set

abbrev FrequencyKernel := Plane → Plane → ℝ → ℂ

def massKernel (F : FrequencyKernel) : SpatialKernel :=
  fun x y => ↑(∫ p, ‖F x y p‖)

def averageKernel (F : FrequencyKernel) : SpatialKernel :=
  fun x y => ∫ p, F x y p

structure Absolute (F : FrequencyKernel) : Prop where
  meas : Measurable (fun z : (Plane × Plane) × ℝ => F z.1.1 z.1.2 z.2)
  integrable : ∀ x y, Integrable (F x y)
  bound : Controlled (massKernel F)

lemma Absolute.controlled {F : FrequencyKernel} (hF : Absolute F) :
    Controlled (averageKernel F) := by
  refine ⟨hF.meas.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  obtain ⟨g,h,hg,hh,hb⟩ := hF.bound.2
  refine ⟨g,h,hg,hh,fun x y => ?_⟩
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (hb x y))
  rw [massKernel,Complex.norm_real]
  exact Real.le_norm_self _

variable {n : ℕ} {F : Fin (n+1) → FrequencyKernel}

def frequencyProduct (F : Fin (n+1) → FrequencyKernel)
    (X : Fin (n+1) → Plane) (P : Fin (n+1) → ℝ) : ℂ :=
  ∏ i, F i (X i) (X (i+1)) (P i)

lemma frequency_integrable (hF : ∀ i, Absolute (F i)) (X : Fin (n+1) → Plane) :
    Integrable (frequencyProduct F X) :=
  Integrable.fintype_prod (f:=fun i => F i (X i) (X (i+1))) (μ:=fun _ => volume)
    (fun i => (hF i).integrable _ _)

lemma frequency_average (F : Fin (n+1) → FrequencyKernel)
    (X : Fin (n+1) → Plane) :
    (∫ P, frequencyProduct F X P) = closedPath (fun i => averageKernel (F i)) X :=
  integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ) (fun i => F i (X i) (X (i+1)))

lemma frequency_mass (F : Fin (n+1) → FrequencyKernel)
    (X : Fin (n+1) → Plane) :
    (∫ P, ‖frequencyProduct F X P‖) = ‖closedPath (fun i => massKernel (F i)) X‖ := by
  simp only [frequencyProduct,closedPath,massKernel,norm_prod,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ)
    (fun i p => ‖F i (X i) (X (i+1)) p‖)

lemma frequencyProduct_integrable (hF : ∀ i, Absolute (F i)) :
    Integrable (Function.uncurry (frequencyProduct F))
      ((volume : Measure (Fin (n+1) → Plane)).prod (volume : Measure (Fin (n+1) → ℝ))) := by
  have hm : Measurable (Function.uncurry (frequencyProduct F)) := by
    have hX (i : Fin (n+1)) : Measurable (fun X : Fin (n+1) → Plane => X i) := measurable_pi_apply _
    have hP (i : Fin (n+1)) : Measurable (fun P : Fin (n+1) → ℝ => P i) := measurable_pi_apply _
    unfold Function.uncurry frequencyProduct
    refine Finset.measurable_prod _ fun i _ => ?_
    exact (hF i).meas.comp
      ((((hX i).prodMk (hX (i+1))).comp measurable_fst).prodMk ((hP i).comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (frequency_integrable hF),?_⟩
  simp only [Function.uncurry_apply_pair,frequency_mass]
  exact (closedPath_integrable (fun i => (hF i).bound)).norm

theorem frequency_swap (hF : ∀ i, Absolute (F i)) :
    (∫ X, closedPath (fun i => averageKernel (F i)) X) = ∫ P, ∫ X, frequencyProduct F X P := by
  simp_rw [← frequency_average]
  exact integral_integral_swap (frequencyProduct_integrable hF)

end Polygon.Hexagon.Packet.Spectral.Window
