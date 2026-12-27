import Polygon.OrbitHexWaveSommerfeldSlabChart
import Polygon.OrbitWordParamConeUniversal
import Polygon.OrbitHexWaveSommerfeldKernelChain

/-! The frequency density of a single physical kernel. The time and
frequency integrations are absolutely convergent uniformly in both
spatial arguments, even for rays on a grazing locus. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate

variable (W : Slab) (C : Cutoff) (h t : ℝ) {δ : ℝ} {T : Plane → Plane}

def waveDensity (δ : ℝ) (T : Plane → Plane) (x y : Plane) (p : ℝ) : ℂ :=
  (C.chi 3 p : ℂ) * (W.test h p t).weakKernel δ (T x) (T y)

def waveKernel (δ : ℝ) (T : Plane → Plane) (x y : Plane) : ℂ :=
  (2*π*h)⁻¹ • ∫ p, waveDensity W C h t δ T x y p

def slabKernel (K : Body) (W : Slab) (C : Cutoff) (h t δ : ℝ)
    (T : Plane → Plane) (m : FilterMask) : Window.SpatialKernel :=
  fun x y => (interior K.pts).indicator (fun z => waveKernel W C h t δ T z y * m.f y) x

lemma density_chi_cont : Continuous (C.chi 3) := by
  have hr : Continuous (fun t : ℝ => t ^ ((↑(3:ℕ):ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  exact C.band.continuous.mul hr

lemma waveDensity_meas (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    {Ω : Type} [MeasurableSpace Ω] {x y : Ω → Plane} {p : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) :
    Measurable (fun z => waveDensity W C h t δ T (x z) (y z) (p z)) :=
  (Complex.continuous_ofReal.measurable.comp ((density_chi_cont C).measurable.comp hp)).mul
    (W.physical_meas hd (hT.comp hx) (hT.comp hy) hp h t)

lemma waveKernel_meas (hd : δ ∈ Ioo 0 π) (hT : Measurable T) :
    Measurable (Function.uncurry (waveKernel W C h t δ T)) :=
  (measurable_const (a:=(2*π*h)⁻¹)).smul (StronglyMeasurable.integral_prod_right' (ν:=volume)
    (waveDensity_meas W C h t hd hT (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd).stronglyMeasurable).measurable

lemma waveDensity_bound {a : ℝ} (ha : 0 < a) :
    ∃ F : ℝ → ℝ, Integrable F ∧ ∀ δ ∈ Ioo (0:ℝ) π, a ≤ π-δ →
      ∀ (T : Plane → Plane) (x y : Plane) (p : ℝ),
        ‖waveDensity W C h t δ T x y p‖ ≤ F p := by
  obtain ⟨M,_,hm⟩ := W.universal ha
  let F (p : ℝ) := ‖C.chi 3 p‖ * (M*(1+|p/h|))
  have hc : HasCompactSupport (C.chi 3) := C.band.compact.mul_right
  have hf : Continuous F := (density_chi_cont C).norm.mul (by fun_prop)
  refine ⟨F,hf.integrable_of_hasCompactSupport hc.norm.mul_right,fun δ hd hδ T x y p => ?_⟩
  rw [waveDensity,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hm δ hd hδ (T x) (T y) h p t) (norm_nonneg _)

lemma waveDensity_data (hd : δ ∈ Ioo 0 π) (hT : Measurable T) :
    ∃ M : ℝ, ∀ x y, Integrable (waveDensity W C h t δ T x y) ∧
      (∫ p, ‖waveDensity W C h t δ T x y p‖) ≤ M := by
  obtain ⟨F,hF,hb⟩ := waveDensity_bound W C h t (sub_pos.mpr hd.2)
  refine ⟨∫ p, F p,fun x y => ?_⟩
  have hi : Integrable (waveDensity W C h t δ T x y) :=
    hF.mono' (waveDensity_meas W C h t hd hT measurable_const measurable_const
      measurable_id).aestronglyMeasurable (Eventually.of_forall (hb δ hd le_rfl T x y))
  exact ⟨hi,integral_mono hi.norm hF (hb δ hd le_rfl T x y)⟩

lemma waveKernel_bound (hd : δ ∈ Ioo 0 π) (hT : Measurable T) :
    ∃ M : ℝ, ∀ x y, ‖waveKernel W C h t δ T x y‖ ≤ M := by
  obtain ⟨M,hm⟩ := waveDensity_data W C h t hd hT
  refine ⟨‖(2*π*h)⁻¹‖*M,fun x y => ?_⟩
  rw [waveKernel,norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (hm x y).2)
    (norm_nonneg _)

end Polygon.Hexagon.Packet.Spectral.Region
