import Polygon.CapacityHelmKernel
import Polygon.StrictRayleigh

/-! Pointwise control of the scale derivative, and the distributional
Helmholtz equation on a general open set. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff NNReal

def ζ (u : Plane) := ‖u‖^2 * g' (1 - ‖u‖^2) - φ u

lemma ζ_bound : ∃ C : ℝ, ∀ u, ‖ζ u‖ ≤ C := by
  have hc : HasCompactSupport ζ := by
    apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _)
    refine closure_minimal ?_ isClosed_closedBall
    intro u hu
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    apply hu
    rw [ζ,φ_off h.le,g',expNegInvGlue.zero_of_nonpos (by nlinarith)]
    ring
  have hd : ContDiff ℝ ∞ g := by
    rw [show g = deriv expNegInvGlue from funext fun t => (glue_deriv t).deriv.symm]
    exact ContDiff.deriv' (show ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) expNegInvGlue by
      simpa using (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff))
  have hg : Continuous g' := by
    rw [show g' = deriv g from funext fun t => (g_deriv t).deriv.symm]
    exact (ContDiff.deriv' (n:=1) (hd.of_le (show (1:WithTop ℕ∞)+1 ≤ ∞ by decide))).continuous
  exact hc.exists_bound_of_continuous
    (((continuous_norm.pow 2).mul (hg.comp (continuous_const.sub (continuous_norm.pow 2)))).sub
      smooth_φ.cd.continuous)

lemma scale_lap (x y : Plane) {r : ℝ} (hr : 0 < r) :
    lap (rescale ψ x r) y / (2*r) = 2 / r^3 * rescale ζ x r y := by
  rw [ψ_eq x hr,lap_radial]
  change 4*(1/r^2)*((1/r^2)*‖y-x‖^2*g' (arg x r (1/r^2) y) - g (arg x r (1/r^2) y)) / (2*r) = _
  have he : arg x r (1/r^2) y = 1 - ‖r⁻¹ • (y-x)‖^2 := by
    rw [arg,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
    field_simp
  rw [he]
  unfold rescale ζ φ
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
  field_simp
  ring

def Equation (U : Set Plane) (f : Plane → ℝ) (Λ : ℝ) : Prop :=
  ∀ u : Plane → ℝ, Trials.Smooth u → tsupport u ⊆ U →
    (∫ y, f y * lap u y) = -Λ * ∫ y, f y * u y

lemma equation_of_weak {K : Body} {z : Pair} {Λ : ℝ} (hz : z ∈ H0 K) (hw : Weak K z Λ) :
    Equation (interior K.pts) z.1 Λ := by
  have hi {v : Plane → ℝ} (hv : Trials.Smooth v) :
      inner ℝ z.1 (pair hv).1 = ∫ y, z.1 y * v y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(scalar_mem hv).coeFn_toLp] with y hy
    change inner ℝ (z.1 y) ((scalar_mem hv).toLp _ y) = _
    rw [hy,Real.inner_apply,mul_comm]
  intro u hu hs
  have he := hw (pair hu) ((tests K).le_topologicalClosure ⟨u,hu,hs,rfl⟩)
  rw [green hz hu,hi (lap_smooth hu),hi hu] at he
  rw [neg_mul,← he,neg_neg]

end Polygon.Strict.Helm
