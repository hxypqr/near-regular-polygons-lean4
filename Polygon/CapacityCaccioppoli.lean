import Polygon.CapacityCalculus

/-! The harmonic test with a localized extension of the boundary trace.
The L² error is controlled by compactness. The other error is linear in
the strip height and hence in the ground-state energy. -/
noncomputable section
namespace Polygon.Capacity
open Filter Real
open scoped RealInnerProductSpace Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {z : ℕ → ℝ}

/-- On the inner region the gradient of the test function
η²(w - extension) is the field g = η² ∇w plus errors. The quantity
z is bounded by the localized energy before normalization. -/
def Cutoff (D : Calculus C.inclusion Ω W) (z : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∃ v ∈ (P i).K, ∃ g : W,
    |z i| ≤ ⟪D.grad ((P i).missing 0),g⟫ ∧
      ‖D.grad v - g‖ ≤ A * (‖C.inclusion ((P i).missing 0)‖ + (P i).energy 0)

theorem Cutoff.small (h : Cutoff D z)
    (hpos : ∀ i, 0 < (P i).energy 0)
    (hzero : Tendsto (fun i => (P i).energy 0) atTop (𝓝 0)) :
    Tendsto (fun i => z i / (P i).energy 0) atTop (𝓝 0) := by
  obtain ⟨A,_,hg⟩ := h
  have ht := ((C.missing_small 0).add hzero.sqrt).const_mul A
  rw [sqrt_zero,zero_add,mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hg] with i hi
  obtain ⟨v,hv,g,hz,hg'⟩ := hi
  have he := (hpos i).ne'
  have hn : ‖(P i).missing 0‖ ≠ 0 := by
    intro hn
    exact he (by rw [Pair.energy,hn]; norm_num)
  have hbound : |z i| ≤ ‖(P i).missing 0‖ *
      (A * (‖C.inclusion ((P i).missing 0)‖ + (P i).energy 0)) := by
    have hu := abs_real_inner_le_norm (D.grad ((P i).missing 0)) (D.grad v - g)
    rw [inner_sub_right,D.grad.inner_map_map,(P i).missing_orthogonal 0 hv,
      zero_sub,abs_neg,D.grad.norm_map] at hu
    exact (hz.trans (le_abs_self _)).trans (hu.trans
      (mul_le_mul_of_nonneg_left hg' (norm_nonneg _)))
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hpos i)]
  refine le_trans (div_le_div_of_nonneg_right hbound (hpos i).le) ?_
  simp only [Pair.energy,sqrt_sq (norm_nonneg _)]
  apply le_of_eq
  field_simp

end Polygon.Capacity
