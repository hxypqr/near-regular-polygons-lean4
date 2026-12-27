import Polygon.CapacityHelmKernel

/-! The three dimensional radial kernel used after the exponential
lift of the weak Helmholtz solution. We use the product norm for
topology and the sum of squares for the radial variable. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

abbrev Space := Plane × ℝ
def height (Λ : ℝ) (s : ℝ) := exp (√Λ * s)
def lift (f : Plane → ℝ) (Λ : ℝ) (p : Space) := f p.1 * height Λ p.2

lemma height_deriv (Λ s : ℝ) : HasDerivAt (height Λ) (√Λ * height Λ s) s := by
  unfold height
  simpa [mul_comm (exp _)] using ((hasDerivAt_id' s).const_mul (√Λ)).exp

lemma lift_cont {f : Plane → ℝ} (Λ : ℝ) (hf : Continuous f) : Continuous (lift f Λ) := by
  unfold lift height
  fun_prop

def d (p : Space) := ‖p.1‖^2 + p.2^2
def a (r : ℝ) (p : Space) := 1 - d p/r^2
def h (r : ℝ) (p : Space) := g (a r p) / r^3
def bump (r : ℝ) (p : Space) := expNegInvGlue (a r p)
def horiz (r : ℝ) (p : Space) := 4*(1/r^2)*((1/r^2)*‖p.1‖^2*g' (a r p) - g (a r p))
def vertical (r : ℝ) (p : Space) := 4/r^4*p.2^2*g' (a r p) - 2/r^2*g (a r p)

lemma hd : ContDiff ℝ ∞ d :=
  (contDiff_fst.norm_sq (𝕜:=ℝ)).add (contDiff_snd.pow 2)

lemma ha (r : ℝ) : ContDiff ℝ ∞ (a r) := contDiff_const.sub (hd.div_const _)

lemma hg : ContDiff ℝ ∞ g := by
  rw [show g = deriv expNegInvGlue from funext fun t => (glue_deriv t).deriv.symm]
  exact ContDiff.deriv' (show ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) expNegInvGlue by
    simpa using (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff))

lemma hg' : Continuous g' := by
  rw [show g' = deriv g from funext fun t => (g_deriv t).deriv.symm]
  exact (ContDiff.deriv' (n:=1) (hg.of_le (show (1:WithTop ℕ∞)+1 ≤ ∞ by decide))).continuous

lemma smooth_h (r : ℝ) : ContDiff ℝ ∞ (h r) := (hg.comp (ha r)).div_const _

lemma cont_bump (r : ℝ) : Continuous (bump r) :=
  (expNegInvGlue.contDiff.comp (ha r)).continuous

lemma cont_horizontal (r : ℝ) : Continuous (horiz r) :=
  continuous_const.mul ((continuous_const.mul (continuous_norm.comp continuous_fst |>.pow 2) |>.mul
    (hg'.comp (ha r).continuous)).sub (hg.continuous.comp (ha r).continuous))

lemma cont_vertical (r : ℝ) : Continuous (vertical r) :=
  ((continuous_const.mul (continuous_snd.pow 2)).mul (hg'.comp (ha r).continuous)).sub
    (continuous_const.mul (hg.continuous.comp (ha r).continuous))

variable {r : ℝ} {p : Space}

lemma d_ge : ‖p‖^2 ≤ d p := by
  rw [Prod.norm_def,d,Real.norm_eq_abs]
  rcases le_total ‖p.1‖ |p.2| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma outside (hr : 0 < r) (hp : r ≤ ‖p‖) :
    expNegInvGlue (a r p) = 0 ∧ g (a r p) = 0 ∧ g' (a r p) = 0 := by
  have hh : a r p ≤ 0 := by
    rw [a,sub_nonpos,le_div_iff₀ (by positivity : 0 < r^2),one_mul]
    exact (pow_le_pow_left₀ hr.le hp 2).trans d_ge
  simp [g,g',expNegInvGlue.zero_of_nonpos hh]

lemma compact (_hr : 0 < r) {F : Space → ℝ} (hf : ∀ p : Space, r ≤ ‖p‖ → F p = 0) :
    HasCompactSupport F := by
  apply (isCompact_closedBall (0:Space) r).of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ isClosed_closedBall
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_ge fun h => hp (hf p h)

lemma cp_h (hr : 0 < r) : HasCompactSupport (h r) :=
  compact hr fun _ hp => by rw [h,(outside hr hp).2.1,zero_div]

lemma cp_bump (hr : 0 < r) : HasCompactSupport (bump r) :=
  compact hr fun _ hp => (outside hr hp).1

lemma cp_horiz (hr : 0 < r) : HasCompactSupport (horiz r) :=
  compact hr fun _ hp => by simp [horiz,(outside hr hp).2.1,(outside hr hp).2.2]

lemma cp_vertical (hr : 0 < r) : HasCompactSupport (vertical r) :=
  compact hr fun _ hp => by simp [vertical,(outside hr hp).2.1,(outside hr hp).2.2]

end Polygon.Strict.Helm.Lift
