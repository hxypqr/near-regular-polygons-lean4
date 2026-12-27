import Polygon.OrbitHexWaveSommerfeldMovingWave

/-! Compact continuous Fourier data and differentiation of its oscillatory synthesis. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


structure Data where
  F : Plane → ℂ
  cont : Continuous F
  compact : HasCompactSupport F

namespace Data
variable (d : Data)

def angular (t : ℝ) (x ζ : Plane) : ℝ :=
  -2*π*t*‖ζ‖ + 2*π*⟪ζ,x⟫_ℝ

def field (t : ℝ) (x : Plane) : ℂ := ∫ ζ, phase (angular t x ζ)*d.F ζ

lemma mode_int (a : Plane → ℝ) (ha : Continuous a) :
    Integrable (fun ζ => phase (a ζ)*d.F ζ) :=
  ((phase_smooth.continuous.comp ha).mul d.cont).integrable_of_hasCompactSupport
    d.compact.mul_left

def jet (b : Plane → ℝ) (hb : Continuous b) : Data where
  F ζ := ↑(b ζ) * Complex.I * d.F ζ
  cont := ((Complex.continuous_ofReal.comp hb).mul continuous_const).mul d.cont
  compact := d.compact.mul_left

lemma line_derivative (a b : Plane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ ζ, phase (a ζ + t*b ζ) * d.F ζ)
      (∫ ζ, phase (a ζ + s*b ζ) * (d.jet b hb).F ζ) s := by
  let A := fun (t : ℝ) (ζ : Plane) => a ζ + t*b ζ
  have hA (t : ℝ) : Continuous (A t) := ha.add (continuous_const.mul hb)
  let G := fun (t : ℝ) (ζ : Plane) => phase (A t ζ) * d.F ζ
  let H := fun (t : ℝ) (ζ : Plane) => phase (A t ζ) * (d.jet b hb).F ζ
  have hG (t : ℝ) : Integrable (G t) := d.mode_int _ (hA t)
  have hH (t : ℝ) : Integrable (H t) := (d.jet b hb).mode_int _ (hA t)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=G) (F':=H) (x₀:=s) (s:=univ) (bound:=fun ζ => ‖H s ζ‖) (by simp)
    (Eventually.of_forall fun t => (hG t).aestronglyMeasurable)
    (hG s) (hH s).aestronglyMeasurable ?_ (hH s).norm ?_).2
  · filter_upwards with ζ t _
    simp only [H,norm_mul,norm_phase,le_refl]
  filter_upwards with ζ t _
  have he := ((((hasDerivAt_id' t).mul_const (b ζ)).const_add (a ζ)).ofReal_comp.mul_const
    Complex.I).cexp.mul_const (d.F ζ)
  convert! he using 1
  simp only [H,A,phase,jet,one_mul]
  ring

lemma smooth (t : ℝ) : ContDiff ℝ ∞ (d.field t) := by
  let g := fun ζ : Plane => phase (-2*π*t*‖ζ‖) * d.F ζ
  have hg : Continuous g := (phase_smooth.continuous.comp (by fun_prop)).mul d.cont
  have hk : HasCompactSupport g := d.compact.mul_left
  have hp : ContDiff ℝ ∞ (𝓕 g) := by
    apply VectorFourier.contDiff_fourierIntegral (innerSL ℝ)
    intro k _
    exact (((continuous_id.norm.pow k).mul hg.norm)).integrable_of_hasCompactSupport
      hk.norm.mul_left
  have he : d.field t = fun x => (𝓕 g) (-x) := by
    ext1 x
    rw [field,Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with ζ
    rw [angular,phase_add,inner_neg_right,neg_mul,neg_mul_neg,smul_eq_mul]
    simp only [g,phase]
    ring
  rw [he]
  exact hp.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => -z))
end Data

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

