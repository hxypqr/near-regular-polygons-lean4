import Polygon.CapacityLocalTest
import Polygon.CapacityVerticalProduct

/-! The explicit weak product rule for a cutoff and the vertical
extension implies the localized test hypotheses. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set Side
open scoped Topology ENNReal

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair Strict.Scalar V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω Strict.Vector} {e : Plane → Ω}
    {u : ℕ → C(Ω,ℝ)} {f : ℕ → ℝ → ℝ} {c v : ℕ → Plane} {K : ℕ → Body} {a b h : ℝ}

theorem LocalTest.of_product {r d L : ℝ} (hr : 0 < r) (hre : r < edge)
    (hd : 0 < d) (hL : d ≤ L)
    (ht : ∀ᶠ i in atTop, ∃ U : ℝ → ℝ → ℝ, Reflected U r d L ∧
      ∃ w ∈ (P i).K, ∃ g t : Strict.Vector,
      VerticalProduct t (c i) (v i) (Side.trace U (f i)) r d L ∧
      ∀ᵐ p ∂volume, ∃ (α : ℝ) (β : Plane),
        (p ∉ cut (c i) (v i) (K i) a b h → D.grad ((P i).missing 0) p ≠ 0 →
          |u i (e p)| ≤ |α|) ∧
        ‖β‖ ≤ L ∧ g p = α^2 • D.grad ((P i).missing 0) p ∧
        D.grad w p = g p + C.inclusion ((P i).missing 0) p • β - t p) :
    LocalTest D e u f c v K a b h := by
  refine ⟨r,d,L,hr,hre,hd,hL,?_⟩
  filter_upwards [ht] with i hi
  obtain ⟨U,hU,w,hw,g,t,hv,hp⟩ := hi
  refine ⟨U,hU,w,hw,g,t,?_,hv.columns (hd.le.trans hL),?_⟩
  · filter_upwards [hp] with p hpp
    obtain ⟨α,β,ha,_,hg,_⟩ := hpp
    exact ⟨α,hg,ha⟩
  filter_upwards [hp] with p hpp
  obtain ⟨α,β,_,hβ,_,hw'⟩ := hpp
  rw [hw',sub_add_cancel,add_sub_cancel_left,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hβ (norm_nonneg _)

end Polygon.Capacity
