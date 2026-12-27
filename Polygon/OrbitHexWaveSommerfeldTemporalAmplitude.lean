import Polygon.OrbitHexWaveSommerfeldTemporalPhysical

/-! Resolve each temporal response into a compact smooth amplitude
and its exact linear frequency phase, including the derivative term. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open scoped ContDiff

variable (W : Slab) (C : Cutoff)

def coeff (δ : ℝ) (x y : Plane) (h u p : ℝ) : ℂ :=
  (Ioc W.lo W.hi).indicator (fun v =>
    (2*π*h)⁻¹ • ((C.chi 3 p : ℂ) *
      -(deriv W.χ v + W.χ v * ((p:ℂ) / h * Complex.I)) *
      (Sector.retardedPair δ x y v : ℂ))) u

lemma coeff_support (δ : ℝ) (x y : Plane) (h u p : ℝ)
    (hp : p ∉ tsupport C.band.weight) :
    coeff W C δ x y h u p = 0 := by
  by_cases hu : u ∈ Ioc W.lo W.hi <;>
    simp [coeff,hu,Cutoff.chi,image_eq_zero_of_notMem_tsupport hp]

variable {C} (hc : Away C)

include hc in
lemma coeff_smooth (δ : ℝ) (x y : Plane) (h u : ℝ) :
    ContDiff ℝ ∞ (coeff W C δ x y h u) := by
  have hw := smooth_chi hc
  by_cases hu : u ∈ Ioc W.lo W.hi
  · change ContDiff ℝ ∞ (fun p => coeff W C δ x y h u p)
    simp only [coeff,indicator_of_mem hu]
    change ContDiff ℝ ∞ (fun p : ℝ => (2*π*h)⁻¹ •
      (Complex.ofRealCLM (C.chi 3 p) * -(deriv W.χ u +
      W.χ u * (Complex.ofRealCLM p / h * Complex.I)) * (Sector.retardedPair δ x y u:ℂ)))
    fun_prop
  have hz : coeff W C δ x y h u = 0 := by ext1 p; simp [coeff,hu]
  rw [hz]
  exact contDiff_const

lemma response_formula (δ : ℝ) (x y : Plane) {h : ℝ} (hh : 0 < h) (t u : ℝ) :
    response W hc δ x y h t u =
      ∫ p, coeff W C δ x y h u p * phase (p/h*(u-t)) := by
  by_cases hu : u ∈ Ioc W.lo W.hi
  · rw [response,indicator_of_mem hu,pulse_eq W hc hh,← integral_mul_const,← integral_smul]
    apply integral_congr_ae
    filter_upwards with p
    rw [coeff,indicator_of_mem hu,Sector.Test.weight]
    change (2*π*h)⁻¹ • ((C.chi 3 p:ℂ) *
      -deriv (fun v => W.χ v * phase (p/h*(v-t))) u *
      (Sector.retardedPair δ x y u:ℂ)) = _
    rw [timed_derivative W.smooth,Complex.ofReal_div,Complex.real_smul,Complex.real_smul]
    ring
  simp [response,coeff,hu]

end Polygon.Hexagon.Packet.Spectral.Temporal
