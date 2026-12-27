import Polygon.CornerRateKernelDirichlet

/-! Almost-everywhere diagonal identification of the killed kernel.
Continuity is needed only at the point where the row is tested.
The second half-time row may be discontinuous on a null set. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

structure Rows (K : Body) extends Flow K where
  represents : ∀ t > 0, ∀ x, killed K t x =ᵐ[volume] ⇑(embed K (row t x))

variable {K : Body}

private lemma same_at {f g : Plane → ℝ} {x : Plane}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f =ᵐ[volume] g) :
    f x = g x := by
  by_contra hn
  have hu : {y | ¬ f y = g y} ∈ 𝓝 x :=
    (hf.prodMk_nhds hg) (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (f x,g x) ∈ (Set.diagonal ℝ)ᶜ from hn))
  exact (Measure.measure_pos_of_mem_nhds volume hu).ne' (ae_iff.mp h)

lemma Rows.test_at (D : Rows K) {t : ℝ} (ht : 0 < t) (v : H K) {x : Plane}
    (hp : ∀ᵐ z ∂(volume : Measure Plane), ContinuousAt (fun y => killed K t y z) x) :
    ContinuousAt (fun y => ⟪embed K v,embed K (D.row t y)⟫) x := by
  let f := embed K v
  let F := fun y z => f z * killed K t y z
  have he : (fun y => ⟪embed K v,embed K (D.row t y)⟫) =
      (fun y => ∫ z, F y z ∂volume) := by
    funext y
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [D.represents t ht y] with z hz
    rw [Real.inner_apply,← hz]
  rw [he]
  let g := K.pts.indicator (fun z => ‖f z‖ * (1/(4*π*t)))
  have hi : Integrable g volume := by
    apply (integrable_indicator_iff K.compact.measurableSet).mpr
    exact (integrableOn_Lp_of_measure_ne_top f (by norm_num)
      K.compact.measure_lt_top.ne).norm.mul_const _
  refine continuousAt_of_dominated ?_ ?_ hi ?_
  · apply Eventually.of_forall
    intro y
    exact (Lp.aestronglyMeasurable f).mul
      ((Lp.aestronglyMeasurable (embed K (D.row t y))).congr (D.represents t ht y).symm)
  · apply Eventually.of_forall
    intro y
    filter_upwards with z
    by_cases hz : z ∈ K.pts
    · simp only [g,F,indicator_of_mem hz,norm_mul]
      exact mul_le_mul_of_nonneg_left (upper K ht y z) (norm_nonneg _)
    simp [g,F,hz,outside K t y z hz]
  filter_upwards [hp] with z hz
  exact continuousAt_const.mul hz

theorem Rows.trace_at (D : Rows K) {t : ℝ} (ht : 0 < t)
    (hd : ∀ᵐ x ∂(volume : Measure Plane), ContinuousAt (fun y => killed K t x y) x)
    (hp : ∀ᵐ x ∂(volume : Measure Plane), ∀ᵐ z ∂(volume : Measure Plane),
      ContinuousAt (fun y => killed K (t/2) y z) x) :
    ∀ᵐ x ∂(volume : Measure Plane), HasSum (fun j => term K t j x) (killed K t x x) := by
  filter_upwards [D.toFlow.coefficients,hd,hp] with x hx hc hz
  have he := same_at hc (D.test_at (half_pos ht) (D.row (t/2) x) hz)
    ((D.represents t ht x).trans (half_identity D.toFlow hx ht))
  rw [he]
  exact diagonal_series D.toFlow hx ht

end Polygon.CornerRate.Kernel
