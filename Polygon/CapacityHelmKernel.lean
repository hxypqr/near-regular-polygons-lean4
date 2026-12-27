import Polygon.StrictRadial

/-! Compact radial kernels for a local Helmholtz average. The scaling
derivative of the normalized first kernel is the Laplacian of the
second kernel, up to a scalar. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

def g (s : ℝ) := s⁻¹^2 * expNegInvGlue s
def g' (s : ℝ) := (s⁻¹^2 * (s⁻¹^2 - 2*s⁻¹)) * expNegInvGlue s

lemma glue_deriv (s : ℝ) : HasDerivAt expNegInvGlue (g s) s := by
  simpa [g] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s

lemma g_deriv (s : ℝ) : HasDerivAt g (g' s) s := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X * Polynomial.X) s
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,mul_one,Polynomial.eval_add] at h
  unfold g g'
  simpa only [pow_two,two_mul] using h

def ψ (u : Plane) := expNegInvGlue (1 - ‖u‖^2)
def φ (u : Plane) := g (1 - ‖u‖^2)

lemma ψ_off {u : Plane} (h : 1 ≤ ‖u‖) : ψ u = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

lemma φ_off {u : Plane} (h : 1 ≤ ‖u‖) : φ u = 0 := by
  change _ * ψ u = 0
  rw [ψ_off h,mul_zero]

lemma smooth_ψ : Trials.Smooth ψ := by
  simpa [radial,Function.comp_def,arg] using! radial_smooth (0:Plane) one_pos one_pos

lemma smooth_φ : Trials.Smooth φ := by
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = deriv expNegInvGlue from funext fun t => (glue_deriv t).deriv.symm]
    exact ContDiff.deriv' (show ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) expNegInvGlue by simpa using (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff))
  have hs : ContDiff ℝ ∞ (fun x : Plane => 1-‖x‖^2) := contDiff_const.sub (contDiff_id.norm_sq (𝕜 := ℝ))
  refine ⟨hg.comp hs,(isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _) ?_⟩
  refine closure_minimal ?_ isClosed_closedBall
  intro u hu
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_ge fun h => hu (φ_off h)

def mass := ∫ u, φ u

lemma mass_pos : 0 < mass := by
  refine integral_pos_of_integrable_nonneg_nonzero smooth_φ.cd.continuous
    (smooth_φ.cd.continuous.integrable_of_hasCompactSupport smooth_φ.cp)
    (fun _ => mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)) (x := 0) ?_
  simp [φ,g]

def rescale (f : Plane → ℝ) (x : Plane) (r : ℝ) (y : Plane) :=
  f (r⁻¹ • (y-x))

def base (x : Plane) (r : ℝ) (y : Plane) := rescale φ x r y / r^2

lemma ψ_eq (x : Plane) {r : ℝ} (hr : 0 < r) :
    rescale ψ x r = radial x r (1/r^2) := by
  funext y
  simp only [rescale,ψ,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,radial,
    Function.comp_apply,arg]
  congr 1
  field_simp

lemma φ_eq (x y : Plane) {r : ℝ} (hr : 0 < r) :
    rescale φ x r y = g (arg x r (1/r^2) y) := by
  simp only [rescale,φ,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,arg]
  congr 1
  field_simp

lemma scale_deriv (x y : Plane) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => base x s y) (lap (rescale ψ x r) y / (2*r)) r := by
  have hh : HasDerivAt (fun s => arg x s (1/s^2) y)
      (2*‖y-x‖^2/r^3) r := by
    have hs := (hasDerivAt_id' r).pow 2
    have ha := ((hasDerivAt_const r (1:ℝ)).div hs (show r^2 ≠ 0 by positivity)).mul
      (hs.sub_const (‖y-x‖^2))
    convert! ha using 1
    simp only [Pi.pow_apply, Pi.div_apply]
    field_simp
    ring
  have hd := ((g_deriv _).comp r hh).div ((hasDerivAt_id' r).pow 2) (show r^2 ≠ 0 by positivity)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (show (fun s => base x s y) =ᶠ[𝓝 r]
      fun s => (g ∘ fun t => arg x t (1/t^2) y) s / s^2 from ?_)
  · rw [ψ_eq x hr,lap_radial]
    convert! hd using 1
    change 4*(1/r^2)*((1/r^2)*‖y-x‖^2*g' (arg x r (1/r^2) y) - g (arg x r (1/r^2) y)) / (2*r) = _
    simp only [Function.comp_apply, Pi.pow_apply]
    field_simp
    ring
  filter_upwards [lt_mem_nhds hr] with s hs
  rw [base,φ_eq _ _ hs]
  rfl

end Polygon.Strict.Helm
