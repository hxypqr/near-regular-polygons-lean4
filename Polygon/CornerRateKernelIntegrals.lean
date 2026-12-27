import Polygon.CornerRateKernelRows
import Polygon.TailTilingForms

/-! Bounds for scalar heat tests in the actual energy space. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Tail.Physical
open scoped RealInnerProductSpace

variable {K : Body} {t : ℝ} {x : Plane}

lemma embed_zero (v : H K) :
    ∀ᵐ y ∂volume, y ∉ interior K.pts → embed K v y = 0 :=
  Strict.vanish (K:=K) (z:=Capacity.Dirichlet.realize K v.val) v.property

lemma embed_integrable (v : H K) : Integrable (⇑(embed K v)) volume := by
  have hi := integrableOn_Lp_of_measure_ne_top (embed K v) (by norm_num)
    K.compact.measure_lt_top.ne
  apply ((integrable_indicator_iff K.compact.measurableSet).mpr hi).congr
  filter_upwards [embed_zero v] with y hy
  by_cases hk : y ∈ K.pts
  · exact indicator_of_mem hk _
  · rw [indicator_of_notMem hk,hy (fun h => hk (interior_subset h))]

lemma pos_kernel (K : Body) (ht : 0 < t) (x y : Plane) : 0 ≤ killed K t x y :=
  mul_nonneg (by positivity) measureReal_nonneg

lemma osc_integrable (ht : 0 < t) (v : H K) (w : H K)
    (hr : killed K t x =ᵐ[volume] ⇑(embed K w)) :
    Integrable (fun y => killed K t x y * |embed K v y - embed K v x|) volume := by
  have hi := (int_mul (embed K w) (embed K v)).sub
    ((embed_integrable w).mul_const (embed K v x))
  apply hi.abs.congr
  filter_upwards [hr] with y hy
  simp only [Pi.sub_apply,← mul_sub,abs_mul]
  rw [← hy,abs_of_nonneg (pos_kernel K ht x y)]

end Polygon.CornerRate.Kernel
