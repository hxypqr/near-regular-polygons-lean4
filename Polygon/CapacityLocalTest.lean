import Polygon.CapacityRankOne
import Polygon.CapacityPrincipal
import Polygon.CapacityColumn
import Polygon.CapacityTraceChart

/-! A test in the concrete pair model. All gradient assertions here
are pointwise identities or inequalities on the plane. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set Side
open scoped Topology ENNReal

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair Strict.Scalar V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω Strict.Vector} {e : Plane → Ω}
    {u : ℕ → C(Ω,ℝ)} {f : ℕ → ℝ → ℝ} {c v : ℕ → Plane} {K : ℕ → Body} {a b h : ℝ}

def LocalTest (D : Calculus C.inclusion Ω Strict.Vector) (e : Plane → Ω) (u : ℕ → C(Ω,ℝ))
    (f : ℕ → ℝ → ℝ) (c v : ℕ → Plane) (K : ℕ → Body) (a b h : ℝ) : Prop :=
  ∃ r d L : ℝ, 0 < r ∧ r < edge ∧ 0 < d ∧ d ≤ L ∧ ∀ᶠ i in atTop,
    ∃ U : ℝ → ℝ → ℝ, Reflected U r d L ∧
      ∃ w ∈ (P i).K, ∃ g t : Strict.Vector,
      Principal e (cut (c i) (v i) (K i) a b h) (u i) (D.grad ((P i).missing 0)) g ∧
      Columns t (c i) (v i) (Side.trace U (f i)) r d L ∧
      ∀ᵐ p ∂volume, ‖D.grad w p + t p - g p‖ ≤ L * ‖C.inclusion ((P i).missing 0) p‖

theorem LocalTest.chart (ht : LocalTest D e u f c v K a b h) (he : Measurable e)
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1) :
    TraceChart D f (fun i => ∫ p, (u i p)^2 ∂residue e (D.field ((P i).missing 0))
      (c i) (v i) (K i) a b h) := by
  obtain ⟨r,d,L,hr,hre,hd,hL,ht'⟩ := ht
  refine ⟨r,d,L,hr,hre,hd,hd.le.trans hL,?_⟩
  filter_upwards [ht',hv] with i hi hvi
  obtain ⟨U,hU,w,hw,g,t,hg,hc,hp⟩ := hi
  obtain ⟨B,hB,hb⟩ := test_remainder (hd.le.trans hL) hp
  exact ⟨U,hU,w,hw,g,t,B,hg.bound he (cut_meas _ hvi _ _ _ _),hB,
    hc.energy hvi hr hre hd hL,hb⟩

end Polygon.Capacity
