import Polygon.HeatGermGeneration
import Polygon.HeatGermMinimalQuotient
import Polygon.OrbitDegreeCount

/-! # Analytic generation in dimension dim(A₊/A₊²)

Minimality concerns analytic composition of scalar invariant germs on the
marked slice. The comparison class is independent of the heat trace. -/
noncomputable section
namespace Polygon
open CornerRate HeatSample OrbitFactor OrbitMark MeasureTheory Set Filter
variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι] {m : ℕ}

def AnalyticGeneration (hn : 3 ≤ n) (hR : Regular n R) (m : ℕ) : Prop :=
  FiniteDimensional ℝ (Indecomposables n) ∧ Module.finrank ℝ (Indecomposables n) = m ∧
  m ≤ (3*n-3).choose n - 1 ∧
  (∀ k (a : space n → Fin k → ℝ), GeneratesGerms a → m ≤ k) ∧
  ∀ I : Set ℝ, IsOpen I → I ⊆ Ioi 0 → I.Nonempty →
    (∀ᵐ t : Fin m → ℝ ∂volume.restrict {t : Fin m → ℝ | ∀ i, t i ∈ I},
      Function.Injective t ∧ GeneratesGerms (observations hn hR t)) ∧
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ I) ∧ Function.Injective t ∧
      GeneratesGerms (observations hn hR t)

theorem HeatSample.generation (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    (hm : Module.finrank ℝ (Row ι) = m) : AnalyticGeneration hn hR m := by
  have he := Tri.row_card.symm.trans hm
  exact ⟨indecomposable_finite hn,(indecomposable_dimension A).trans he,
    he ▸ Dihedral.count hn A,fun _ _ ha => he ▸ ha.card A,fun I ho hp hne =>
      ⟨ae_germs_on hn hR A gen he I ho hp,exists_germs_on hn hR A gen he I ho hp hne⟩⟩

theorem triangle_germs (hR : Regular 3 R) : AnalyticGeneration (by decide) hR 3 :=
  HeatSample.generation (by decide) hR (Dihedral.invariants (by decide))
    (triangle_generation hR Sector.classical_polygon) (selected_triangle_dimension _)

theorem square_germs (hR : Regular 4 R) : AnalyticGeneration (by decide) hR 7 :=
  HeatSample.generation (by decide) hR (Dihedral.invariants (by decide))
    (square_generation hR) (selected_square_dimension _)

theorem rank_germs (hn : 3 ≤ n) (hR : Regular n R) (h : RankInput hn hR) :
    AnalyticGeneration hn hR (Module.finrank ℝ (Indecomposables n)) :=
  HeatSample.generation hn hR (Dihedral.invariants hn)
    (h.generation (Tail.marked_estimates hn hR).expansion Sector.classical_polygon
      (Tail.marked_contours hn hR)) (indecomposable_equiv (Dihedral.invariants hn)).symm.finrank_eq

end Polygon
