import Polygon.HeatJetAxis
import Polygon.HeatJetSpanDual

/-! # Spanning of invariant Taylor polynomials from the moving-axis estimates

There is no upper bound involving the number of sides in the first theorem.
Only wave estimates at the requested positive orders are used. The version
with a single AxisData hypothesis covers all orders up to the number of
sides. At order zero any nonempty collection of positive times suffices. -/

noncomputable section
namespace Polygon.HeatJetSpan
open OrbitMark OrbitMark.Closing OrbitFactor Transfer.Shear.Core
variable {n : ℕ} [NeZero n] {R : Body} {I : Set ℝ}

/-- Order zero holds for all polygons in the chart, including the hexagon. -/
theorem span_zero (hn : 3 ≤ n) (hR : Regular n R)
    (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR 0 '' I) = polynomials n 0 := by
  have he (t : ℝ) : raw hn hR 0 t = heat (body hn hR 0) t • (1 : space n → ℝ) := by
    funext x
    simp [raw,Wave.jet,Wave.part,iteratedFDeriv_zero_apply]
  obtain ⟨u,hu⟩ := hi
  have hu' := (HeatSample.heat_strict_pos (body hn hR 0) (show 0 < u from hp hu)).ne'
  have h1 : (1 : space n → ℝ) ∈ Submodule.span ℝ (raw hn hR 0 '' I) := by
    have hr : raw hn hR 0 u ∈ Submodule.span ℝ (raw hn hR 0 '' I) :=
      Submodule.subset_span ⟨u,hu,rfl⟩
    rw [he] at hr
    exact (Submodule.smul_mem_iff _ hu').mp hr
  rw [← span_of_detects hn hR 0 (fun _ hd hk => (hk.not_gt hd).elim)
    isOpen_Ioi (Set.nonempty_Ioi : (Set.Ioi (0:ℝ)).Nonempty) (Set.Subset.refl _)]
  refine le_antisymm (Submodule.span_mono (Set.image_mono hp)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,_,rfl⟩
  rw [he]
  exact Submodule.smul_mem _ _ h1

/-- Adjoining the whole line of constant functions preserves full spanning. -/
theorem with_constants {k : ℕ} {S : Submodule ℝ (↥(space n) → ℝ)}
    (hs : S = polynomials n k) :
    S ⊔ Submodule.span ℝ {(1 : space n → ℝ)} = polynomials n k := by
  rw [hs,sup_eq_left,Submodule.span_singleton_le_iff_mem]
  exact mem_polynomials.mpr ⟨.const _ 1,fun _ => rfl⟩

variable {hn : 3 ≤ n} {hR : Regular n R} {h₅ : 5 ≤ n} {h₆ : n ≠ 6}
    {W : Bool → Word ↥(space n)} {H : ∀ c, Arms.Realized c (W c)}

/-- Full spanning at any prescribed order, using only the corresponding
finite range of moving-axis estimates. -/
theorem axis_span (k : ℕ)
    (ha : ∀ d, 0 < d → d ≤ k → Arms.AxisAt h₅ h₆ H hn hR d)
    (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) = polynomials n k :=
  span_of_bands hn hR h₅ h₆ k (fun d hd hk => (ha d hd hk).band hd) ho hi hp

theorem axis_span_upto (ha : Arms.AxisData h₅ h₆ H hn hR) {k : ℕ} (hk : k ≤ n)
    (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) = polynomials n k :=
  axis_span k (fun _ hd hj => ha.at_degree hd (hj.trans hk)) ho hi hp

/-- The manuscript formulation, with the constants explicitly included. -/
theorem axis_span_with_constants (k : ℕ)
    (ha : ∀ d, 0 < d → d ≤ k → Arms.AxisAt h₅ h₆ H hn hR d)
    (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) ⊔ Submodule.span ℝ {(1 : space n → ℝ)} =
      polynomials n k :=
  with_constants (axis_span k ha ho hi hp)

end Polygon.HeatJetSpan
