import Polygon.CapacityTraceEnergy
import Polygon.CapacityTraceTest

/-! The local Sobolev test from coordinate identities. Its only
extension-energy input is a formula in terms of the two derivatives of
the cutoff product. -/
noncomputable section
namespace Polygon.Capacity
open Side Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ}

/-- The weak derivative of the cutoff test splits into a principal
term, a cutoff derivative and the cutoff extension of the trace.
No asymptotic bound on the extension is required. -/
def TraceChart (D : Calculus C.inclusion Ω W) (f : ℕ → ℝ → ℝ) (z : ℕ → ℝ) : Prop :=
  ∃ r d L : ℝ, 0 < r ∧ r < edge ∧ 0 < d ∧ 0 ≤ L ∧ ∀ᶠ i in atTop,
    ∃ u : ℝ → ℝ → ℝ, Reflected u r d L ∧
      ∃ v ∈ (P i).K, ∃ (g t : W) (B : H →L[ℝ] W),
      |z i| ≤ ⟪D.grad ((P i).missing 0),g⟫ ∧ ‖B‖ ≤ L ∧
      ExtensionEnergy (Side.trace u (f i)) r L (‖t‖^2) ∧
      D.grad v = g + B (C.inclusion ((P i).missing 0)) - t

theorem TraceChart.test (h : TraceChart D f z) (hc : Contact f)
    (ht : ∀ a b, 0 < a → a < b → b < 1 →
      TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)) : TraceTest D f z := by
  obtain ⟨r,d,L,hr,hre,hd,hL,he⟩ := h
  let A := max L (Real.sqrt (5*L^3)*(2*L))
  have ha : 0 < edge-r := sub_pos.mpr hre
  have hb : edge+r < 1 := by unfold edge at hre ⊢; linarith
  have hab : edge-r < edge+r := by linarith
  refine ⟨r,A,hr,hre,hL.trans (le_max_left ..),?_⟩
  filter_upwards [he,hc.interior _ hr hre,
    Metric.tendstoUniformlyOn_iff.mp (ht _ _ ha hab hb) d hd] with i hi h₁ h₂
  obtain ⟨u,hu,v,hv,g,t,B,hg,hB,hE,hv'⟩ := hi
  have hf (x) (hx : x ∈ ball edge r) : f i x ∈ Icc 0 d := by
    have hx' := side_mem (mem_ball.mp hx)
    have hw := h₂ x hx'
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (h₁.2 _ hx')] at hw
    exact ⟨h₁.2 _ hx',hw.le⟩
  intro m hm hm'
  refine ⟨v,hv,g,t,B,hg,hB.trans (le_max_left ..),?_,hv'⟩
  have hh := hE.norm_bound (hu.control hL hm hm' hf) hL (by positivity)
  rw [← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hm)

end Polygon.Capacity
