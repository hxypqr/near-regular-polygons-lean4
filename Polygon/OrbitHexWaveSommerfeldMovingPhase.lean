import Polygon.OrbitSpatialCoherentModulation
import Polygon.OrbitHexWaveSommerfeldDirectionsScale

/-! Derivatives of the second-order phase in the moving Fourier
coordinates. Factor out the slowly varying scale before estimating. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}

def velocity (ξ : Plane) := Shear.Billiard.Angular.unitDir ξ

def center (x ξ : Plane) (t : ℝ) := x + t • velocity ξ

def frequency (h : ℝ) (ξ η : Plane) := ξ + (2*π*√h) • η

def drift (ξ : Plane) (s t : ℝ) (η : Plane) := phase (t * bend ξ s η)

lemma bend_scale (ξ : Plane) (s R : ℝ) (η : Plane) :
    bend ξ s (R • η) = R^2 * bend ξ (s*R) η := by
  simp only [bend,radialDen,radialSlope,smul_smul,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,←mul_assoc s R,←mul_sub,←mul_div_assoc]

lemma drift_scale (ξ : Plane) (s t R : ℝ) :
    (fun η => drift ξ s t (R • η)) = drift ξ (s*R) (t*R^2) := by
  ext1 η
  simp only [drift,bend_scale,mul_assoc]

lemma phase_iterate (j : ℕ) : iteratedDeriv j phase =
    fun t => Complex.I^j * phase t := by
  induction j with
  | zero => simp
  | succ j ih =>
    ext1 t
    rw [iteratedDeriv_succ,ih]
    have he : HasDerivAt phase (Complex.I * phase t) t := by
      convert! ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp using 1
      simp [phase,mul_comm]
    rw [(he.const_mul (Complex.I^j)).deriv,pow_succ,mul_assoc]

lemma phase_norm (j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ j phase x‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,phase_iterate,norm_mul,norm_pow,
    Complex.norm_I,one_pow,norm_phase,one_mul]

lemma phase_smooth : ContDiff ℝ ∞ phase :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

def curve (p : Params) (u : Plane) := p.2.2 * bend p.1 p.2.1 u

lemma curve_smooth {p : Params} (hu : |p.2.1| * ‖u‖ < ‖p.1‖) :
    ContDiffAt ℝ ∞ (Function.uncurry curve) (p,u) := by
  obtain ⟨hv,ht,hn⟩ := radial_regular hu
  have h₁ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.1.1) (p,u) := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.2) (p,u) := by fun_prop
  have h₃ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.1.2.1) (p,u) := by fun_prop
  have h₄ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.1.2.2) (p,u) := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun z : Params × Plane => radialSlope z.1.1 z.2) (p,u) :=
    ((((h₁.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul h₁).inner ℝ h₂)
  have hd : ContDiffAt ℝ ∞ (fun z : Params × Plane =>
      radialDen z.1.1 z.1.2.1 z.2) (p,u) :=
    ((h₁.add (h₃.smul h₂)).norm ℝ ht).add ((h₁.norm ℝ hv).add (h₃.mul hs))
  exact h₄.mul (((h₂.norm_sq ℝ).sub (hs.pow 2)).div hd hn.ne')

theorem curve_bound (hr : 0 < r) (R : ℝ) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ p ∈ bounded r R, ∀ u ∈ closedBall (0:Plane) 1,
      ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j (curve p) u‖ ≤ M := by
  have hc := (bounded_compact r R).prod (isCompact_closedBall (0:Plane) 1)
  choose M hM using fun i : Fin (k+1) => hc.exists_bound_of_continuousOn
    (f:=fun z => iteratedFDeriv ℝ i.val (curve z.1) z.2)
    fun z hz => (smooth_partial_iterated
      (curve_smooth (regular_of_mem hr hz.1 hz.2)) _).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (Set.finite_range M).bddAbove
  refine ⟨max 1 B,le_max_left ..,fun p hp u hu j hj => ?_⟩
  let i : Fin (k+1) := ⟨j,by omega⟩
  exact (hM i (p,u) ⟨hp,hu⟩).trans ((hB (Set.mem_range_self i)).trans (le_max_right ..))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

