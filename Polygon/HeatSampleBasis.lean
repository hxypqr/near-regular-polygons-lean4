import Polygon.HeatSampleOrders

/-! # Generic observation tuples of size equal to the row dimension

One more linear form than the dimension of the dual always gives a
linear relation. Applying the analytic slicing argument to the whole
space therefore detects every unit vector for almost every positive
tuple of the basis size. -/
noncomputable section
namespace Polygon
open Set MeasureTheory OrbitFactor CornerRate Filter
variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι]

namespace HeatSample

open MvPolynomial in
theorem thin_univ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ (E →L[ℝ] ℝ) = m) :
    Thin (univ : Set E) (m+1) := by
  intro L
  have h : ¬LinearIndependent ℝ L := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,hm] at hc
    omega
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨∑ i, C (c i) * X i,?_,?_⟩
  · intro hz
    apply hj
    simpa [mul_ite] using congrArg (eval (fun i => if i = j then (1:ℝ) else 0)) hz
  intro v _
  simpa using congrArg (fun f : E →L[ℝ] ℝ => f v) hc

theorem ae_basis (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    {m : ℕ} (hm : Module.finrank ℝ (Row ι) = m) :
    ∀ᵐ t : Fin m → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → Detects A ((Tail.marked_estimates hn hR).marked.fullRow A ∘ t)) := by
  have h := ae_good (fun _ ht => time_analytic hn hR A ht) gen.span isClosed_univ
    (fun _ _ _ _ => mem_univ _) (thin_univ hm)
  filter_upwards [h,ae_injective m] with t hd hi
  exact ⟨hi,fun ht v hv _ => hd ht v (mem_univ _) hv⟩

theorem ae_basis_heat (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    {m : ℕ} (hm : Module.finrank ℝ (Row ι) = m) :
    ∀ᵐ t : Fin m → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → LocalHeat n R t (1/(n:ℝ))) := by
  filter_upwards [ae_basis hn hR A gen hm] with t h
  exact ⟨h.1,fun ht => local_heat hn hR A t ht (h.2 ht)⟩

end HeatSample

theorem triangle_heat_three_ae (hR : Regular 3 R) :
    ∀ᵐ t : Fin 3 → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → LocalHeat 3 R t (1/3)) := by
  simpa using HeatSample.ae_basis_heat (by decide : 3 ≤ 3) hR (Dihedral.invariants (by decide))
    (triangle_generation hR Sector.classical_polygon) (selected_triangle_dimension _)

theorem square_heat_seven_ae (hR : Regular 4 R) :
    ∀ᵐ t : Fin 7 → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → LocalHeat 4 R t (1/4)) := by
  simpa using HeatSample.ae_basis_heat (by decide : 3 ≤ 4) hR (Dihedral.invariants (by decide))
    (square_generation hR) (selected_square_dimension _)

end Polygon
