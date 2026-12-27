import Polygon.CapacityControl
import Polygon.CapacityCaccioppoli

/-! Localization of the interior energy in the side chart. The graph
bounds used when extending the boundary trace are obtained by convexity. -/
noncomputable section
namespace Polygon.Capacity
open Filter Side
open scoped RealInnerProductSpace Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ}

/-- Local Sobolev calculus for a cutoff test. The principal term is
g = 1_K η² ∇w, the operator B differentiates η², and t is the gradient
of the cutoff extension of the boundary trace. The test is only needed
for graphs controlled in height and Lipschitz constant by m. -/
def TraceTest (D : Calculus C.inclusion Ω W) (f : ℕ → ℝ → ℝ) (z : ℕ → ℝ) : Prop :=
  ∃ r A : ℝ, 0 < r ∧ r < edge ∧ 0 ≤ A ∧ ∀ᶠ i in atTop,
    ∀ m : ℝ, 0 ≤ m → Controlled (f i) r m →
    ∃ v ∈ (P i).K, ∃ (g t : W) (B : H →L[ℝ] W),
      |z i| ≤ ⟪D.grad ((P i).missing 0),g⟫ ∧ ‖B‖ ≤ A ∧ ‖t‖ ≤ A*m ∧
      D.grad v = g + B (C.inclusion ((P i).missing 0)) - t

theorem TraceTest.cutoff (h : TraceTest D f z) (he : ∀ i, 0 < (P i).energy 0)
    (hF : Graph (normalized f (fun i => (P i).energy 0))) : Cutoff D z := by
  obtain ⟨r,A,hr,hre,hA,hT⟩ := h
  obtain ⟨M,hM,hc⟩ := hF.control he hr hre
  refine ⟨A*(1+M),by positivity,?_⟩
  filter_upwards [hc,hT] with i hi htest
  obtain ⟨v,hv,g,t,B,hg,hB,ht,hd⟩ := htest _ (mul_nonneg hM (he i).le) hi
  refine ⟨v,hv,g,hg,?_⟩
  let w := C.inclusion ((P i).missing 0)
  have hu : ‖B w‖ ≤ A * ‖w‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  rw [hd,sub_right_comm,add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ((add_le_add hu ht).trans ?_)
  change A * ‖w‖ + A * (M * (P i).energy 0) ≤ A * (1+M) * (‖w‖ + (P i).energy 0)
  nlinarith [mul_nonneg hA (he i).le,
    mul_nonneg (mul_nonneg hA hM) (norm_nonneg w)]

end Polygon.Capacity
