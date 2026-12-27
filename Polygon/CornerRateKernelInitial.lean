import Polygon.CornerRateKernelOscillation
import Polygon.CornerRateKernelMass

/-! # The initial trace on the Dirichlet energy space

The Gaussian envelope controls the oscillation of an energy vector at
each of its Lebesgue points. The surviving mass tends to one in the
interior, and the vector vanishes almost everywhere on the complement.
This eliminates the initial-value hypothesis from the weak equation. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {K : Body} {w : ℝ → Plane → H K}

set_option maxHeartbeats 800000 in
lemma comparison (h : Represents K w) (v : H K) {t : ℝ} (ht : 0 < t) (x : Plane) :
    |⟪embed K v,embed K (w t x)⟫ - (∫ y, killed K t x y) * embed K v x| ≤
      ∫ y, killed K t x y * |embed K v y - embed K v x| := by
  have hi : Integrable (killed K t x) volume := (embed_integrable _).congr (h t ht x).symm
  have he : ⟪embed K v,embed K (w t x)⟫ =
      ∫ y, embed K (w t x) y * embed K v y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with y
    rw [Real.inner_apply,mul_comm]
  rw [he, ← integral_mul_const, ← integral_sub (int_mul _ _) (hi.mul_const _)]
  refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards [h t ht x] with y hy
  rw [← hy, ← mul_sub, abs_mul, abs_of_nonneg (pos_kernel K ht x y)]

lemma Represents.initial (h : Represents K w) (v : H K) :
    ∀ᵐ x ∂(volume : Measure Plane), Tendsto (fun t => ⟪embed K v,embed K (w t x)⟫)
      (𝓝[>] (0:ℝ)) (𝓝 (embed K v x)) := by
  filter_upwards [osc_limit h v,embed_zero v] with x ho hx
  have hc : Tendsto (fun t => (∫ y, killed K t x y) * embed K v x)
      (𝓝[>] (0:ℝ)) (𝓝 (embed K v x)) := by
    by_cases hi : x ∈ interior K.pts
    · simpa only [one_mul] using (mass_limit K hi).mul_const (embed K v x)
    · simp only [hx hi,mul_zero]
      exact tendsto_const_nhds
  have hz : Tendsto (fun t => ⟪embed K v,embed K (w t x)⟫ -
      (∫ y, killed K t x y) * embed K v x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ ho
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_eq_abs]
    exact comparison h v ht x
  simpa only [sub_add_cancel,zero_add] using hz.add hc

structure WeakRows (K : Body) where
  row : ℝ → Plane → H K
  represents : Represents K row
  weakHeat : ∀ v : H K, ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => ⟪embed K v, embed K (row s x)⟫) (-⟪v,row t x⟫) t

def WeakRows.rows (D : WeakRows K) : Rows K where
  row := D.row
  represents := D.represents
  weakHeat := D.weakHeat
  initial := D.represents.initial

def Evolution : Prop := ∀ K : Body, Nonempty (WeakRows K)

theorem Evolution.diagonal (D : Evolution) : Construction.HeatDiagonal :=
  HeatEquation.diagonal (fun K => (D K).map WeakRows.rows)

end Polygon.CornerRate.Kernel
