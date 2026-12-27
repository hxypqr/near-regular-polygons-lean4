import Polygon.CornerRateKernelClassical

/-! # Control of the free quadratic form on the killed kernel row -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Capacity.Dirichlet
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {a h t : ℝ}

def cost (a : ℝ) := 2*(1/(4*π*a))/a

lemma row_step (K : Body) (ht : 0 < t) (hh : 0 < h) (x y : Plane) :
    killed K (t+h) x y ≤ mean h (killed K t x) y := by
  have hi : Integrable (fun z => gauss h y z * killed K t x z) volume := by
    apply ((gauss_int hh y).norm.mul_const (1/(4*π*t))).mono'
      ((show Measurable (gauss h y) by unfold gauss;fun_prop).mul
        (measurable_row K t x)).aestronglyMeasurable
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (upper K ht x z) (norm_nonneg _)
  rw [← reproduces K t ht h hh x y]
  apply integral_mono (row_mul K ht hh x y) hi
  intro z
  dsimp only
  rw [mul_comm (killed K t x z)]
  exact mul_le_mul_of_nonneg_right (dominates K hh y z) (pos_kernel K ht x z)

lemma row_cost (K : Body) (ha : 0 < a) (ht : a ≤ t) (hh : 0 < h)
    (hh' : h ≤ a/2) (x : Plane) :
    (∫ y, killed K t x y * killed K t x y) -
    (∫ y, killed K t x y * mean h (killed K t x) y) ≤ cost a * h := by
  have hp := ha.trans_le ht
  have hi := row_integrable K hp x
  have hl : killed K (2*t+h) x x ≤ ∫ y, killed K t x y * mean h (killed K t x) y := by
    rw [show 2*t+h=t+(t+h) by ring,← reproduces K t hp (t+h) (add_pos hp hh) x x]
    apply integral_mono (row_mul K hp (add_pos hp hh) x x) (mean_int hh hi hi)
    intro y
    exact mul_le_mul_of_nonneg_left (row_step K hp hh x y) (pos_kernel K hp x y)
  rw [reproduces K t hp t hp x x,← two_mul]
  exact (sub_le_sub_left hl _).trans ((reproduces K).slope x ha ht hh hh')

end Polygon.CornerRate.Kernel
