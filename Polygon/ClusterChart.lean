import Polygon.Chart
import Polygon.ClusterBody
import Polygon.ClusterSeries

/-! # From spectral shifts on each reference cluster to the chart input

The nonzero-cut input concerns sums of eigenvalue shifts. Its series and
four-time sign conditions are on the limiting reference spectrum alone.
The zero-cut subsequence requires no shift data.
-/

noncomputable section
namespace Polygon.Clusters
open Finset Filter
open scoped Topology

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A version of the convex-cut input expressed before applying the heat
weights, restricted to positive cuts. -/
def ShiftData (D : Chart n R E) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss D.Q (K i)) →
    ∃ (φ : ℕ → ℕ) (w : Set.range (eigen R) → ℝ), StrictMono φ ∧
      ShiftLimit (fun i => eigen (D.Q (K (φ i)))) (fun i => eigen (K (φ i)))
        (fun i => loss D.Q (K (φ i))) (eigen R) w ∧
      (∀ t > 0, Summable (response w t)) ∧
      Four.Detection (fun t => ∑' Λ, response w t Λ)

theorem cut_limits_of_shifts (D : Chart n R E) (S : SpectrumFacts)
    (hcomplete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (hcont : ∀ K : ℕ → Body, Approaches K R → ∀ j,
      Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)))
    (hshift : ShiftData D) : D.CutLimits := by
  intro K hK
  by_cases hz : ∃ᶠ i in atTop, loss D.Q (K i) = 0
  · obtain ⟨φ,hφ,hzero⟩ := extraction_of_frequently_atTop hz
    refine ⟨φ,fun _ _ => 0,fun _ => 0,hφ,?_,fun _ _ => tendsto_const_nhds,Or.inl hzero⟩
    intro H t _
    simp only [hzero,div_zero]
    exact tendsto_const_nhds
  have hpos : ∀ᶠ i in atTop, 0 < loss D.Q (K i) :=
    (not_frequently.mp hz).mono fun i h => lt_of_le_of_ne (D.loss_nonneg S _) (Ne.symm h)
  obtain ⟨σ,hσ,hσ'⟩ := extraction_of_frequently_atTop hpos.frequently
  obtain ⟨φ,w,hφ,hshift',hs,hd⟩ := hshift (K ∘ σ) (hK.subseq hσ) hσ'
  let τ := σ ∘ φ
  have hτ : StrictMono τ := hσ.comp hφ
  let c := fun H t => ∑ Λ ∈ levels (eigen R) (D.m H), response w t Λ
  refine ⟨τ,c,fun t => ∑' Λ, response w t Λ,hτ,?_,
    fun t ht => response_limit D.cofinal (hs t ht),Or.inr hd⟩
  intro H t _
  obtain ⟨r,hr⟩ := hcomplete H
  have h₀ := hK.subseq hτ
  have h := cut_limit (x := fun i => eigen (D.Q (K (τ i))))
    (y := fun i => eigen (K (τ i))) (B := fun i => loss D.Q (K (τ i)))
    (fun i => hσ' (φ i)) (fun i => S.domain (D.encloses _))
    (hcont _ (D.close h₀)) (hcont _ h₀) hshift' hr t
  simpa only [cut_body] using h

end Polygon.Clusters
