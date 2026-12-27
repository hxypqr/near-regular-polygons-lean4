import Polygon.CornerRateKernelSlope
import Polygon.CornerRateKernelMass
import Polygon.CornerRateKernelIntegrals

/-! # Diagonal bounds from the reproducing identity

A bound uniform on all times t ≥ a > 0 follows solely from the kernel's
Gaussian domination and the two-time composition integral. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Set Topology Real
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def Reproduces (K : Body) : Prop :=
  ∀ s > 0, ∀ t > 0, ∀ x y : Plane,
    (∫ z, killed K s x z * killed K t y z) = killed K (s+t) x y

variable {K : Body} {s t a h : ℝ}

lemma row_integrable (K : Body) (ht : 0 < t) (x : Plane) :
    Integrable (killed K t x) volume := by
  have hi : Integrable (K.pts.indicator fun _ : Plane => 1/(4*π*t)) volume :=
    (integrable_indicator_iff K.compact.measurableSet).mpr (integrableOn_const K.compact.measure_lt_top.ne)
  apply hi.mono' (measurable_row K t x).aestronglyMeasurable
  filter_upwards with y
  by_cases hy : y ∈ K.pts
  · rw [indicator_of_mem hy]
    exact upper K ht x y
  simp [hy,outside K t x y hy]

lemma row_mul (K : Body) (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    Integrable (fun z => killed K s x z * killed K t y z) volume := by
  apply ((row_integrable K hs x).norm.mul_const (1/(4*π*t))).mono'
    ((measurable_row K s x).mul (measurable_row K t y)).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (upper K ht y z) (norm_nonneg _)

lemma Reproduces.midpoint (D : Reproduces K) (x : Plane) (hs : 0 < s) (ht : 0 < t) :
    2 * killed K (s+t) x x ≤ killed K (2*s) x x + killed K (2*t) x x := by
  rw [two_mul s,two_mul t,← D s hs t ht,← D s hs s hs,← D t ht t ht,
      ← integral_const_mul,← integral_add (row_mul K hs hs x x) (row_mul K ht ht x x)]
  apply integral_mono ((row_mul K hs ht x x).const_mul _)
    ((row_mul K hs hs x x).add (row_mul K ht ht x x))
  intro z
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (killed K s x z - killed K t x z)]

lemma Reproduces.slope (D : Reproduces K) (x : Plane)
    (ha : 0 < a) (ht : a ≤ t) (hh : 0 < h) (hh' : h ≤ a/2) :
    killed K (2*t) x x - killed K (2*t+h) x x ≤ (2*(1/(4*π*a))/a)*h := by
  refine diagonal_slope (d := fun r => killed K r x x)
    (fun _ hu _ hv => D.midpoint x hu hv) ha ht hh hh' ?_
  intro s hs
  have hp := ha.trans_le hs
  refine ⟨pos_kernel K hp _ _, (le_abs_self _).trans ((upper K hp x x).trans ?_)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

end Polygon.CornerRate.Kernel
