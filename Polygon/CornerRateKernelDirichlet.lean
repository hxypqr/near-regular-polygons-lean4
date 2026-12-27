import Polygon.CornerRateKernelBrownian

/-! Final reduction to the weak Dirichlet equation and spatial
regularity of one specified Brownian transition density. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

structure Dirichlet (K : Body) extends Flow K where
  represents : ∀ t > 0, ∀ x, killed K t x =ᵐ[volume] ⇑(embed K (row t x))
  continuous : ∀ t > 0, Continuous (Function.uncurry (killed K t))

variable {K : Body}

lemma slice (p : Plane → Plane → ℝ) (h : Continuous (Function.uncurry p))
    (x : Plane) : Continuous (p x) :=
  h.comp (show Continuous (fun y : Plane => (x,y)) by fun_prop)

lemma slice' (p : Plane → Plane → ℝ) (h : Continuous (Function.uncurry p))
    (y : Plane) : Continuous (fun x => p x y) :=
  h.comp (show Continuous (fun x : Plane => (x,y)) by fun_prop)

set_option maxHeartbeats 360000

theorem Dirichlet.test (D : Dirichlet K) {t : ℝ} (ht : 0 < t) (v : H K) :
    Continuous (fun y => ⟪embed K v,embed K (D.row t y)⟫) := by
  let f := embed K v
  let F := fun x y => f y * killed K t x y
  have he : (fun y => ⟪embed K v,embed K (D.row t y)⟫) =
      (fun x => ∫ y, F x y ∂volume) := by
    funext x
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [D.represents t ht x] with y hy
    rw [Real.inner_apply,← hy]
  rw [he]
  let g := K.pts.indicator (fun y => ‖f y‖ * (1/(4*π*t)))
  have hi : Integrable g volume := by
    apply (integrable_indicator_iff K.compact.measurableSet).mpr
    exact ((integrableOn_Lp_of_measure_ne_top f (by norm_num) K.compact.measure_lt_top.ne).norm).mul_const _
  refine continuous_of_dominated ?_ ?_ hi ?_
  · intro x
    have hc : Continuous (killed K t x) :=
      slice _ (D.continuous t ht) x
    exact (Lp.memLp f).aestronglyMeasurable.mul hc.aestronglyMeasurable
  · intro x
    filter_upwards with y
    by_cases hy : y ∈ K.pts
    · simp only [g,F,indicator_of_mem hy,norm_mul]
      exact mul_le_mul_of_nonneg_left (upper K ht x y) (norm_nonneg _)
    simp [g,F,hy,outside K t x y hy]
  filter_upwards with y
  exact (show Continuous (fun _ : Plane => f y) from continuous_const).mul (slice' _ (D.continuous t ht) y)

def Dirichlet.localKernel (D : Dirichlet K) : LocalKernel K where
  toFlow := D.toFlow
  kernel := killed K
  version := D.represents
  continuous_row t ht x := slice _ (D.continuous t ht) x
  continuous_test _ ht := D.test ht
  identify _ hs := ae_of_all _ (Kernel.identify K hs)

def WeakDirichlet : Prop := ∀ K, Nonempty (Dirichlet K)

theorem WeakDirichlet.diagonal (h : WeakDirichlet) : HeatDiagonal :=
  Identification.diagonal (fun K => (h K).map Dirichlet.localKernel)

end Polygon.CornerRate.Kernel
