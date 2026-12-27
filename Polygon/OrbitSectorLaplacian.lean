import Polygon.OrbitSectorPhase

/-! # The Laplacian of a separated angular Gaussian -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector.Phase
open Real MeasureTheory Filter Topology Set Strict
open scoped ContDiff

def mode (ν b K : ℝ) (x : Plane) := K * (exp (A ν b x) * sin (B ν x))

def grad (ν b K : ℝ) (i : Fin 2) (x : Plane) :=
  K * (exp (A ν b x) * (U ν b i x * sin (B ν x) + V ν i x * cos (B ν x)))

def diag (ν b K : ℝ) (i : Fin 2) (x : Plane) :=
  K * (exp (A ν b x) *
    (((U ν b i x)^2 + C ν b x - Z ν x*(x i)^2 - (V ν i x)^2)*sin (B ν x)
    + (2*U ν b i x*V ν i x - Z ν x * x i * Y i x)*cos (B ν x)))

variable {x : Plane}

lemma mode_first (hx : x 0 < 0) (ν b K : ℝ) (i : Fin 2) :
    D i (mode ν b K) x = grad ν b K i x := by
  apply Partial.value
  apply ((Partial.const K).mul ((A_deriv hx ν b i).exp.mul (B_deriv hx ν i).sin)).change
  unfold grad
  ring

lemma mode_second (hx : x 0 < 0) (ν b K : ℝ) (i : Fin 2) :
    D i (D i (mode ν b K)) x = diag ν b K i x := by
  have he : D i (mode ν b K) =ᶠ[𝓝 x] grad ν b K i := by
    filter_upwards [((show Continuous (fun y : Plane => y 0) by fun_prop).tendsto x).eventually
      (gt_mem_nhds hx)] with y hy using mode_first hy ν b K i
  change fderiv ℝ (D i (mode ν b K)) x (axis i) = _
  rw [he.fderiv_eq]
  change D i (grad ν b K i) x = _
  apply Partial.value
  have ha := (A_deriv hx ν b i).exp
  have hb := B_deriv hx ν i
  have hu := U_deriv hx ν b i
  have hv := V_deriv hx ν i
  apply ((Partial.const K).mul (ha.mul ((hu.mul hb.sin).add (hv.mul hb.cos)))).change
  unfold diag
  ring

private lemma rad_algebra (hx : x 0 < 0) (ν b : ℝ) :
    ((C ν b x)^2-Z ν x-(ν/Q x)^2)*Q x + 2*C ν b x = 4*b^2*Q x - 4*b*(ν+1) := by
  have hp := Q_pos hx
  unfold C Z
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem mode_lap (hx : x 0 < 0) (ν b K : ℝ) :
    lap (mode ν b K) x = mode ν b K x * (4*b^2*Q x - 4*b*(ν+1)) := by
  rw [lap,Pi.add_apply,mode_second hx,mode_second hx,← rad_algebra hx]
  generalize h : C ν b x = c
  unfold diag mode U V
  rw [h]
  simp only [Y,if_true,if_false,show (1 : Fin 2) ≠ 0 by decide,zero_sub]
  have hq : Q x = x 0 * x 0 + x 1 * x 1 := rfl
  have he : ((c^2-Z ν x-(ν/Q x)^2)*Q x + 2*c) =
      ((c^2-Z ν x-(ν/Q x)^2)*(x 0*x 0 + x 1*x 1) + 2*c) := by
    rw [← hq]
  rw [he]
  ring

lemma mode_smooth (hx : x 0 < 0) (ν b K : ℝ) : ContDiffAt ℝ ∞ (mode ν b K) x := by
  have hp := (Q_pos hx).ne'
  have h₀ := hx.ne
  unfold mode A B
  have hq : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
  have hu : ContDiffAt ℝ ∞ (fun y : Plane => y 1 / y 0) x := by fun_prop
  exact contDiffAt_const.mul
    (((contDiffAt_const.mul (hq.contDiffAt.log hp)).sub
      (contDiffAt_const.mul hq.contDiffAt)).exp.mul
      (contDiffAt_const.mul (contDiffAt_const.sub hu.arctan)).sin)

end CornerRate.Sector.Phase
end Polygon
