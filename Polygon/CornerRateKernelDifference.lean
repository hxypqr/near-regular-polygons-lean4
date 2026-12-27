import Polygon.CornerRateKernelGauss
import Polygon.CornerRateKernelTests

/-! # A uniform interior estimate for one short heat step

Move the compact test to the outer variable. The cost of replacing
the killed transition by the free one is bounded by the lost mass in
the interior times a uniform bound for the other factor. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Metric Capacity.Dirichlet
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {K : Body} {a t h : ℝ}

lemma uniform_row (K : Body) (ha : 0 < a) (ht : a ≤ t) (x y : Plane) :
    ‖killed K t x y‖ ≤ 1/(4*π*a) :=
  (upper K (ha.trans_le ht) x y).trans
    (one_div_le_one_div_of_le (by positivity) (by gcongr))

lemma mean_difference (D : Reproduces K) (ha : 0 < a) (ht : a ≤ t) (hh : 0 < h)
    (x y : Plane) :
    |mean h (killed K t x) y - killed K (t+h) x y| ≤
      (1 - ∫ z, killed K h y z) * (1/(4*π*a)) := by
  have hp := ha.trans_le ht
  have hi : Integrable (fun z => gauss h y z * killed K t x z) volume := by
    apply ((gauss_int hh y).norm.mul_const (1/(4*π*a))).mono'
      ((show Measurable (gauss h y) by unfold gauss;fun_prop).mul
        (measurable_row K t x)).aestronglyMeasurable
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (uniform_row K ha ht x z) (norm_nonneg _)
  have hj := (gauss_int hh y).sub (row_integrable K hh y)
  unfold mean
  rw [← D t hp h hh x y,← gauss_mass hh y,← integral_sub (gauss_int hh y)
    (row_integrable K hh y),← integral_mul_const,← integral_sub hi (row_mul K hp hh x y)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub (row_mul K hp hh x y)).abs (hj.mul_const _) ?_)
  intro z
  dsimp only
  rw [mul_comm (killed K t x z) (killed K h y z),← sub_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (dominates K hh y z))]
  rw [gauss_mass hh y]
  exact mul_le_mul_of_nonneg_left (uniform_row K ha ht x z)
    (sub_nonneg.mpr (dominates K hh y z))

def InteriorLoss : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ (K : Body) (x : Plane),
    ball x r ⊆ interior K.pts → ∀ h : ℝ, 0 < h → 1 - (∫ y, killed K h x y) ≤ C*h^2

def action (K : Body) (x : Plane) (f : Plane → ℝ) (t : ℝ) :=
  ∫ z, killed K t x z * f z

lemma act_int (K : Body) (ht : 0 < t) (x : Plane) {f : Plane → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun z => killed K t x z * f z) volume := by
  apply (hf.norm.const_mul (1/(4*π*t))).mono'
    ((measurable_row K t x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (upper K ht x z) (norm_nonneg _)

lemma test_int (u : functions K) : Integrable u.val volume :=
  (smooth_mem u).cd.continuous.integrable_of_hasCompactSupport (smooth_mem u).cp

set_option maxHeartbeats 650000 in
lemma InteriorLoss.compare (L : InteriorLoss) (D : Reproduces K) (ha : 0 < a)
    (x : Plane) (u : functions K) :
    ∃ M : ℝ, ∀ t : ℝ, a ≤ t → ∀ h : ℝ, 0 < h →
    |(∫ y, killed K t x y * mean h u.val y) - action K x u.val (t+h)| ≤ M*h^2 := by
  obtain ⟨r,hr,hi⟩ := (smooth_mem u).cp.exists_thickening_subset_open isOpen_interior u.property.2
  obtain ⟨C,hC,hb⟩ := L r hr
  refine ⟨(∫ y, |u.val y|) * (C * (1/(4*π*a))),?_⟩
  intro t ht h hh
  have hp := ha.trans_le ht
  have hj := test_int u
  have hk := row_integrable K hp x
  unfold action
  rw [mean_swap hh hk hj,← integral_sub (mean_int hh hj hk)
    (act_int K (add_pos hp hh) x hj),mul_assoc,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((mean_int hh hj hk).sub (act_int K (add_pos hp hh) x hj)).abs
      (hj.abs.mul_const _) ?_)
  intro y
  dsimp only
  rw [mul_comm (killed K (t+h) x y),← mul_sub,abs_mul]
  by_cases hy : u.val y = 0
  · simp [hy]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hball : ball y r ⊆ interior K.pts := fun z hz =>
    hi (mem_thickening_iff.mpr ⟨y,subset_tsupport _ hy,mem_ball.mp hz⟩)
  refine (mean_difference D ha ht hh x y).trans ?_
  rw [mul_right_comm C (1/(4*π*a))]
  exact mul_le_mul_of_nonneg_right (hb K y hball h hh) (by positivity)

end Polygon.CornerRate.Kernel
