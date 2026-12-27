import Polygon.OrbitWordParamModesReal

/-! # The classical cutoff residual on the interior and on open sides -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

open Strict
variable {χ f : Plane → ℝ} {x : Plane}

lemma d_mul (i : Fin 2) (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    D i (χ*f) x = χ x * D i f x + f x * D i χ x := by
  rw [D,fderiv_mul hχ hf,_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply]
  rfl

lemma dd_mul (i : Fin 2) (hχ : ContDiffAt ℝ 2 χ x) (hf : ContDiffAt ℝ 2 f x) :
    D i (D i (χ*f)) x = χ x * D i (D i f) x +
      f x * D i (D i χ) x + 2 * (D i χ x * D i f x) := by
  have h : D i (χ*f) =ᶠ[𝓝 x] χ * D i f + f * D i χ := by
    filter_upwards [hχ.eventually (by simp),hf.eventually (by simp)] with y ha hb
    exact d_mul i (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
  have dd {u : Plane → ℝ} (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (D i u) x :=
    ((hu.fderiv_right (m:=1) (by norm_num)).clm_apply
      (contDiffAt_const (c:=axis i))).differentiableAt (by simp)
  have h₁ := hχ.differentiableAt (by simp)
  have h₂ := hf.differentiableAt (by simp)
  have ha : D i (D i (χ*f)) x = D i (χ * D i f) x + D i (f * D i χ) x := by
    rw [D,h.fderiv_eq,fderiv_add (h₁.mul (dd hf)) (h₂.mul (dd hχ))]
    rfl
  rw [ha,d_mul i h₁ (dd hf),d_mul i h₂ (dd hχ)]
  ring

theorem lap_mul (hχ : ContDiffAt ℝ 2 χ x) (hf : ContDiffAt ℝ 2 f x) :
    lap (χ*f) x = χ x * lap f x + f x * lap χ x + 2 * ⟪grad χ x,grad f x⟫_ℝ := by
  simp only [lap,Pi.add_apply,dd_mul _ hχ hf,PiLp.inner_apply,Fin.sum_univ_two,
    Real.inner_apply,grad_component]
  ring

/-- On open sides use the local smooth continuation of the actual mode.
It preserves the Dirichlet trace of the localized field. -/
theorem side_source (K : Body) (j : ℕ) (hχ : ContDiffAt ℝ 2 χ x)
    (hx : x ∈ K.pts) (hn : x ∉ K.pts.extremePoints ℝ) :
    let u := SideKernel.extended K j;
    -lap (χ*u) x - speed K j^2 * (χ*u) x =
      -2 * ⟪grad χ x,grad u x⟫_ℝ - lap χ x * u x := by
  dsimp only
  rw [lap_mul hχ ((smooth K j hx hn).of_le (by decide)),Pi.mul_apply,
    neg_eq_iff_eq_neg.mp (helmholtz K j hx hn)]
  ring

theorem side_trace (K : Body) (j : ℕ) (χ : Plane → ℝ) (hx : x ∈ frontier K.pts) :
    (χ * SideKernel.extended K j) x = 0 := by
  rw [Pi.mul_apply,trace_zero K j hx,mul_zero]

end DirichletMode

end Polygon.Transfer.NormalForm
