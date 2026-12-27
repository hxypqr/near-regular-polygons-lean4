import Polygon.CornerRateKernelForm
import Polygon.CornerRateKernelClassical

/-! # Convergence of the free bilinear form with one smooth slot -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Capacity.Dirichlet
variable {A : Body} {f : Plane → ℝ}

def form (f g : Plane → ℝ) (h : ℝ) :=
  ((∫ y, f y * g y) - (∫ y, f y * mean h g y))/h

lemma form_limit (u : functions A) (hf : Integrable f volume)
    (hp : Integrable (fun x => f x * u.val x) volume) :
    Tendsto (form f u.val) (𝓝[>] (0:ℝ)) (𝓝 (-(∫ y, f y * Strict.lap u.val y))) := by
  obtain ⟨C,hC,hb⟩ := (generator u).bound
  let F := fun h y => f y * quotient u.val h y
  have he (h : ℝ) : F h = fun y => (f y * mean h u.val y - f y * u.val y)/h := by
    funext y
    unfold F quotient
    rw [← mul_div_assoc,mul_sub]
  have hi (h : ℝ) (hh : 0 < h) : Integrable (F h) volume := by
    rw [he]
    exact ((mean_int hh hf (test_int u)).sub hp).div_const _
  have hl : Tendsto (fun h => ∫ y, F h y) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y, f y * Strict.lap u.val y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖*C)
      ?_ ?_ (hf.norm.mul_const C) ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh using (hi h hh).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards with y
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb y h hh) (norm_nonneg _)
    · filter_upwards with y using ((generator u).limit y).const_mul (f y)
  apply hl.neg.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [he,integral_div,integral_sub (mean_int hh hf (test_int u)) hp,← neg_div,neg_sub]
  rfl

lemma form_self (u : functions A) :
    Tendsto (form u.val u.val) (𝓝[>] (0:ℝ)) (𝓝 (‖(Strict.pair (smooth_mem u)).2‖^2)) := by
  have hu := smooth_mem u
  have he := Strict.green_smooth hu hu
  rw [real_inner_self_eq_norm_sq,Strict.mass_inner] at he
  rw [he]
  exact form_limit u (test_int u) (Strict.smooth_mul_integrable hu hu)

end Polygon.CornerRate.Kernel
