import Polygon.OrbitHexWaveSommerfeldEnvelope

/-! One integration by parts for the slab Fourier multiplier. The
endpoints vanish and the rescaled aperture has uniformly bounded variation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real MeasureTheory Transfer NormalForm.Cone Set Filter

variable {C : Cutoff} (W : Slab) (hc : Away C)

def weight (h t x : ℝ) := signal hc x * W.χ (t+2*π*h*x)

def slope (h t x : ℝ) :=
  deriv (signal hc) x * W.χ (t+2*π*h*x) +
    signal hc x * (deriv W.χ (t+2*π*h*x) * (↑(2*π*h):ℂ))

lemma weight_deriv (h t x : ℝ) :
    HasDerivAt (weight W hc h t) (slope W hc h t x) x := by
  have hg := ((hasDerivAt_id' x).const_mul (2*π*h)).const_add t
  have hf := ((W.smooth.differentiable (by simp)) (t+2*π*h*x)).hasDerivAt
  have hu := hf.scomp x hg
  simpa only [Function.comp_def,mul_one,Complex.real_smul,mul_comm (↑(2*π*h):ℂ),
    weight,slope] using! ((signal hc).hasDerivAt x).mul hu

lemma slope_cont (h t : ℝ) : Continuous (slope W hc h t) := by
  have h₀ := (signal hc).continuous
  have h₁ : Continuous (deriv (signal hc)) :=
    (SchwartzMap.derivCLM ℝ ℂ (signal hc)).continuous
  have h₂ := W.smooth.continuous
  have h₃ := W.smooth.continuous_deriv (by simp)
  unfold slope
  fun_prop

lemma slope_control :
    ∃ F : ℝ → ℝ, Integrable F ∧ (∀ x, 0 ≤ F x) ∧
      ∀ h t x : ℝ, 0 < h → h ≤ 1 → t+2*π*h*x ∈ Icc W.lo W.hi →
        ‖slope W hc h t x‖ ≤ F x := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc W.lo W.hi) W.smooth.continuous.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc W.lo W.hi) (W.smooth.continuous_deriv (by simp)).continuousOn
  let f := deriv (signal hc)
  have hi : Integrable f := (SchwartzMap.derivCLM ℝ ℂ (signal hc)).integrable
  refine ⟨fun x => ‖f x‖ * |B| + ‖signal hc x‖ * (|D| * (2*π)),
    (hi.norm.mul_const _).add ((signal hc).integrable.norm.mul_const _),
    fun _ => by positivity,fun h t x hh hu hx => ?_⟩
  unfold slope
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hB _ hx).trans (le_abs_self _)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul ((hD _ hx).trans (le_abs_self _))
      (mul_le_of_le_one_right (by positivity) hu) (by positivity) (abs_nonneg _)) (norm_nonneg _))

end Polygon.Hexagon.Packet.Spectral.Window

