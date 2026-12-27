import Polygon.TailArcRapid
import Polygon.TailArcSmoothLimit
import Polygon.TailArcUniform
import Polygon.TailArcEstimate

/-! # Smoothness of an exponentially accurate constant term

Sample at reciprocal integer times. The gap between successive samples
decays faster than every inverse power, and secant estimates transfer
this property to each derivative. This argument requires no closed
formula or differentiability hypothesis for the constant term. -/
noncomputable section
namespace Polygon.Tail.Arc
open Set Filter Topology ShapeRate
open scoped ContDiff

variable {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

lemma slice_smooth (h : Quadratic F) (n : ℕ) : ContDiffOn ℝ ∞ (F (step n)) segment := by
  apply contDiffOn_infty.mpr
  intro j
  obtain ⟨_,_,hd⟩ := h j
  exact (hd _ ⟨step_pos n,step_bound n⟩).1

def delta (F : ℝ → ℝ → ℝ) (n : ℕ) := F (step (n+1)) - F (step n)

lemma delta_smooth (h : Quadratic F) (n : ℕ) : ContDiffOn ℝ ∞ (delta F n) segment :=
  (slice_smooth h (n+1)).sub (slice_smooth h n)

lemma delta_eq (h : Quadratic F) (j n : ℕ) {x : ℝ} (hx : x ∈ segment) :
    iteratedDerivWithin j (delta F n) segment x =
      iteratedDerivWithin j (F (step (n+1))) segment x -
      iteratedDerivWithin j (F (step n)) segment x :=
  iteratedDerivWithin_sub hx (uniqueDiffOn_Icc zero_lt_one)
    (contDiffOn_infty.mp (slice_smooth h (n+1)) j x hx)
    (contDiffOn_infty.mp (slice_smooth h n) j x hx)

lemma delta_bound (h : Quadratic F) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ x ∈ segment,
      ‖iteratedDerivWithin j (delta F n) segment x‖ ≤ B*((step n)⁻¹)^2 := by
  obtain ⟨B,hB,hb⟩ := h j
  refine ⟨5*B,by positivity,?_⟩
  intro n x hx
  rw [delta_eq h j n hx]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((hb _ ⟨step_pos (n+1),step_bound _⟩).2 x hx)
    ((hb _ ⟨step_pos n,step_bound _⟩).2 x hx)).trans ?_)
  simp only [step,inv_inv,Nat.cast_add,Nat.cast_one]
  have hh : ((n:ℝ)+1+1)^2 ≤ 4*((n:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
  linarith [mul_le_mul_of_nonneg_left hh hB]

lemma delta_rapid (h : Quadratic F) (hs : Rapid (delta F)) (j : ℕ) :
    Rapid (fun n => iteratedDerivWithin j (delta F n) segment) := by
  have hd (k n : ℕ) : DifferentiableOn ℝ
      (iteratedDerivWithin k (delta F n) segment) segment :=
    (delta_smooth h n).differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) (uniqueDiffOn_Icc zero_lt_one)
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero] using hs
  | succ j ih =>
    simp only [iteratedDerivWithin_succ]
    apply ih.derive (hd j)
    · simpa only [iteratedDerivWithin_succ] using hd (j+1)
    simpa only [iteratedDerivWithin_succ] using delta_bound h (j+1+1)

theorem smooth_constant (h : Quadratic F) {A b : ℝ} (hb : 0 < b)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ segment, ‖F t x - g x‖ ≤ A*damp b t) :
    ContDiffOn ℝ ∞ g segment := by
  have hr : Rapid (fun n => F (step n) - g) :=
    rapid_of_exp hb (step_right.eventually he)
  have hh : Rapid (delta F) := by
    unfold delta
    simpa only [sub_sub_sub_cancel_right] using hr.diff
  refine smooth_limit (fun n => F (step n)) g (slice_smooth h) ?_ ?_
  · intro j
    apply uniform_of_steps
    filter_upwards [delta_rapid h hh j 2] with n hn x hx
    simpa only [delta_eq h j n hx,step] using hn x hx
  intro x hx
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ step_zero
  filter_upwards [hr 1] with n hn
  simpa only [dist_eq_norm,Pi.sub_apply,pow_one] using hn x hx

end Polygon.Tail.Arc
