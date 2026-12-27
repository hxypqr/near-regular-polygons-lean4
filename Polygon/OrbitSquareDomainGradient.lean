import Polygon.OrbitSquareDomainMode
import Polygon.CapacityLipGradient

/-! Actual weak partial derivatives in orthonormal square coordinates. -/

noncomputable section
namespace Polygon.Square.Domain
open Real MeasureTheory Set Filter Topology Tail.Physical Tangential Capacity.Dirichlet

variable {R : Body}

def dx (v : H R) (p : Plane) : ℝ := face (π/4) (v.val.val p)
def dy (v : H R) (p : Plane) : ℝ := CornerRate.tangent (π/4) (v.val.val p)

theorem mode_grad (hR : Regular 4 R) (m n : ℕ) :
    ⇑(mode hR m n).val.val =ᵐ[volume.restrict R.pts] Strict.grad (wave m n) := by
  obtain ⟨_,hu⟩ := wave_lipschitz hR m n
  have hg := lip_gradient (w := (mode hR m n).val) hu (mode_embed hR m n)
  have hF : ∀ᵐ p ∂volume, p ∉ frontier R.pts := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using R.convex.addHaar_frontier volume
  apply (ae_restrict_iff' R.compact.measurableSet).mpr
  filter_upwards [hF,hg] with p hp hp' hr
  have hi : p ∈ interior R.pts := by
    by_contra h
    exact hp ⟨subset_closure hr,h⟩
  have hh : R.pts.indicator (wave m n) =ᶠ[𝓝 p] wave m n := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with q hq
    rw [indicator_of_mem hq]
  rw [hp', Strict.grad, Strict.grad, hh.fderiv_eq]

lemma wave_derivative (m n : ℕ) (p v : Plane) :
    fderiv ℝ (wave m n) p v =
      2 * (m * π) * cos (m * π * X p) * sin (n * π * Y p) * face (π/4) v +
      2 * (n * π) * sin (m * π * X p) * cos (n * π * Y p) * CornerRate.tangent (π/4) v := by
  have hx : HasFDerivAt X (face (π/4)).toContinuousLinearMap p :=
    ((face (π/4)).toContinuousLinearMap.hasFDerivAt).add_const _
  have hy : HasFDerivAt Y (CornerRate.tangent (π/4)).toContinuousLinearMap p :=
    ((CornerRate.tangent (π/4)).toContinuousLinearMap.hasFDerivAt).add_const _
  have he := (((hx.const_mul (m*π)).sin).const_mul 2).mul (hy.const_mul (n*π)).sin
  unfold wave
  erw [he.fderiv]
  simp
  ring

private lemma projected (m n : ℕ) (p : Plane) :
    face (π/4) (Strict.grad (wave m n) p) =
      2 * (m * π) * cos (m * π * X p) * sin (n * π * Y p) ∧
    CornerRate.tangent (π/4) (Strict.grad (wave m n) p) =
      2 * (n * π) * sin (m * π * X p) * cos (n * π * Y p) := by
  let a := 2 * (m * π) * cos (m * π * X p) * sin (n * π * Y p)
  let b := 2 * (n * π) * sin (m * π * X p) * cos (n * π * Y p)
  have he (i : Fin 2) : Strict.grad (wave m n) p i =
      a * face (π/4) (Strict.axis i) + b * CornerRate.tangent (π/4) (Strict.axis i) :=
    (Strict.grad_component _ _ _).trans (wave_derivative _ _ _ _)
  change _ = a ∧ _ = b
  simp only [CornerRate.tangent, face, LinearMap.coe_mk, AddHom.coe_mk]
  rw [he, he]
  simp [face, Strict.axis, CornerRate.tangent, cos_add_pi_div_two, sin_add_pi_div_two,
    cos_pi_div_four, sin_pi_div_four]
  constructor
  · linear_combination (a/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · linear_combination (b/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem mode_dx (hR : Regular 4 R) (m n : ℕ) :
    dx (mode hR m n) =ᵐ[volume.restrict R.pts]
      fun p => 2 * (m * π) * cos (m * π * X p) * sin (n * π * Y p) := by
  filter_upwards [mode_grad hR m n] with p hp
  rw [dx, hp]
  exact (projected m n p).1

theorem mode_dy (hR : Regular 4 R) (m n : ℕ) :
    dy (mode hR m n) =ᵐ[volume.restrict R.pts]
      fun p => 2 * (n * π) * sin (m * π * X p) * cos (n * π * Y p) := by
  filter_upwards [mode_grad hR m n] with p hp
  rw [dy, hp]
  exact (projected m n p).2

end Polygon.Square.Domain
