import Polygon.OrbitHexWaveSommerfeldPiDensity
import Polygon.OrbitHexWaveSommerfeldSpatialKernels

/-! The physical frequency-resolved density satisfies the absolute
integrability criterion needed for the product formula. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate Window

variable (K : Body) (W : Slab) (C : Cutoff) (h t : ℝ) {δ r : ℝ}
    {T : Plane → Plane} {m : FilterMask} {c : Plane}

def slabDensity (K : Body) (W : Slab) (C : Cutoff) (h t δ : ℝ) (T : Plane → Plane)
    (m : FilterMask) : FrequencyKernel :=
  fun x y p => (interior K.pts).indicator
    (fun z => ((2*π*h)⁻¹ • waveDensity W C h t δ T z y p) * m.f y) x

theorem slabDensity_average (δ : ℝ) (T : Plane → Plane) (m : FilterMask) :
    averageKernel (slabDensity K W C h t δ T m) = slabKernel K W C h t δ T m := by
  funext x y
  by_cases hx : x ∈ interior K.pts
  · simp only [averageKernel,slabDensity,slabKernel,waveKernel,indicator_of_mem hx,
      integral_mul_const,integral_smul]
  simp [averageKernel,slabDensity,slabKernel,hx]

lemma slabDensity_meas (hd : δ ∈ Ioo 0 π) (hT : Measurable T) (hf : Measurable m.f) :
    Measurable (fun z : (Plane × Plane) × ℝ =>
      slabDensity K W C h t δ T m z.1.1 z.1.2 z.2) := by
  have he : (fun z : (Plane × Plane) × ℝ =>
      slabDensity K W C h t δ T m z.1.1 z.1.2 z.2) =
      ((fun z : (Plane × Plane) × ℝ => z.1.1) ⁻¹' interior K.pts).indicator
        (fun z => ((2*π*h)⁻¹ • waveDensity W C h t δ T z.1.1 z.1.2 z.2) * m.f z.1.2) := by
    ext1 z
    by_cases hx : z.1.1 ∈ interior K.pts <;> simp [slabDensity,hx]
  rw [he]
  apply Measurable.indicator _ (isOpen_interior.measurableSet.preimage
    (measurable_fst.comp measurable_fst))
  exact ((measurable_const (a:=(2*π*h)⁻¹)).smul (waveDensity_meas W C h t hd hT
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd)).mul
      (hf.comp (measurable_snd.comp measurable_fst))

theorem slabDensity_absolute (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hm : m.InBall c r) (hf : Measurable m.f) :
    Absolute (slabDensity K W C h t δ T m) := by
  have h₁ := slabDensity_meas K W C h t hd hT hf
  obtain ⟨M,hM⟩ := waveDensity_data W C h t hd hT
  have hi := (isOpen_interior (s:=K.pts)).measurableSet
  refine ⟨h₁,fun x y => ?_,Complex.continuous_ofReal.measurable.comp
    (StronglyMeasurable.integral_prod_right' (ν:=volume) h₁.norm.stronglyMeasurable).measurable,
    (interior K.pts).indicator (fun _ => ‖(2*π*h)⁻¹‖*M),fun y => ‖m.f y‖,
    memLp_indicator_const 2 hi _ (Or.inr
      (measure_mono interior_subset |>.trans_lt K.compact.measure_lt_top).ne),
    hm.square.norm,fun x y => ?_⟩
  · change Integrable (fun p => slabDensity K W C h t δ T m x y p)
    by_cases hx : x ∈ interior K.pts
    · simp only [slabDensity,indicator_of_mem hx]
      exact ((hM x y).1.smul ((2*π*h)⁻¹)).mul_const (m.f y)
    simp [slabDensity,hx]
  · rw [massKernel,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg
      fun p => norm_nonneg _)]
    by_cases hx : x ∈ interior K.pts
    · simp only [slabDensity,indicator_of_mem hx,norm_mul,norm_smul,integral_mul_const,
        integral_const_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x y).2
        (norm_nonneg _)) (norm_nonneg _)
    simp [slabDensity,hx]

end Polygon.Hexagon.Packet.Spectral.Region
