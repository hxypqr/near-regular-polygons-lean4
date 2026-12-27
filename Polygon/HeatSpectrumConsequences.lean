import Polygon.HeatSpectrumClosed
import Polygon.HeatGermTheorem

/-! # Exact heat exponents and analytic generation for every polygon order -/
noncomputable section
namespace Polygon
open Set Metric Transfer.Shear.Core Transfer.NormalForm.Sectors.Unfold
variable {n : ℕ} {R : Body} {b : ℝ}

/-- One list of heat times realizes exactly the admissible exponents. -/
theorem all_heat_range (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
      ∀ α, 0 < α → (GlobalConvexHeat n R t α ↔ Exponent n α) ∧
        (LocalConvexHeat n R t α ↔ Exponent n α) := by
  apply HeatExperiment.exact_range hn hR
  obtain ⟨t,hi,ht,J,hJ,h⟩ := (all_complete hn hR hb).2.1
  refine ⟨t,hi,ht,fun α hα => ?_⟩
  obtain ⟨r,C,hr,hC,he⟩ := h α hα
  refine ⟨r,C,hr,hC,?_⟩
  intro P K hp hx δ hd hu hh
  have hd' := (pi_norm_le_iff_of_nonneg hd).mp hh
  obtain ⟨e,he'⟩ := he P K hp hx δ hd hu (.inl (fun i => by
    simpa only [Real.norm_eq_abs] using hd' i))
  exact (gap_le P K e).trans he'

open HeatSample

/-- At any order a generic tuple of the intrinsic minimal cardinality
generates all analytic invariant germs on the marked slice. -/
theorem all_germs [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) :
    AnalyticGeneration hn hR (Module.finrank ℝ (Indecomposables n)) := by
  by_cases h : n ≤ 4
  · exact rank_germs hn hR (WaveRemainders.small hn hR h).data.path.physical.rank
  by_cases h₆ : n = 6
  · have hw : WaveRemainders hn hR := ⟨fun e =>
      (hex_all_hits (by decide) (e ▸ hR : Regular 6 R)).expansion,fun _ hn₆ => (hn₆ h₆).elim⟩
    exact rank_germs hn hR hw.data.path.physical.rank
  have h₅ : 5 ≤ n := by omega
  exact HeatSample.generation hn hR (Dihedral.invariants hn)
    (Arms.all_hits h₅ h₆ (Arms.physicalWords_spec h₅) hn hR).scaled.generation
    (indecomposable_equiv (Dihedral.invariants hn)).symm.finrank_eq

end Polygon
