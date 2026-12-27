import Polygon.CapacityCompact

/-! The moving-domain compactness step from compact embedding on a
single fixed disk, using sequential Banach–Alaoglu and Riesz duality. -/
noncomputable section
namespace Polygon.Capacity
open Filter Metric Set
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]

theorem weak_subseq (w : ℕ → V) {M : ℝ} (hb : ∀ i, ‖w i‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : V), StrictMono φ ∧
      ∀ t : V, Tendsto (fun i => ⟪w (φ i),t⟫) atTop (𝓝 ⟪v,t⟫) := by
  let f (i : ℕ) : WeakDual ℝ V := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V (w i))
  have hf (i : ℕ) : f i ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ V) M := by
    change InnerProductSpace.toDual ℝ V (w i) ∈ closedBall 0 M
    rw [mem_closedBall,dist_zero_right,(InnerProductSpace.toDual ℝ V).norm_map]
    exact hb i
  obtain ⟨l,_,φ,hφ,hl⟩ := WeakDual.isSeqCompact_closedBall ℝ V 0 M hf
  refine ⟨φ,(InnerProductSpace.toDual ℝ V).symm l.toStrongDual,hφ,fun t => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous t).tendsto l).comp hl

variable [CompleteSpace H]

theorem compact_subseq {ι : V →L[ℝ] H} (hc : IsCompactOperator ι) (w : ℕ → V)
    {M : ℝ} (hb : ∀ i, ‖w i‖ ≤ M) :
    ∃ (ψ : ℕ → ℕ) (v : V), StrictMono ψ ∧
      (∀ t : V, Tendsto (fun i => ⟪w (ψ i), t⟫) atTop (𝓝 ⟪v,t⟫)) ∧
      Tendsto (fun i => ι (w (ψ i))) atTop (𝓝 (ι v)) := by
  obtain ⟨φ,v,hφ,hw⟩ := weak_subseq w hb
  have hm (i : ℕ) : ι (w (φ i)) ∈ closure (ι '' closedBall 0 M) :=
    subset_closure ⟨_,by rw [mem_closedBall,dist_zero_right]; exact hb (φ i),rfl⟩
  obtain ⟨u,_,ψ,hψ,hu⟩ := (hc.isCompact_closure_image_closedBall M).tendsto_subseq hm
  have ht (t : V) := (hw t).comp hψ.tendsto_atTop
  have he : ι v = u := by
    apply ext_inner_right ℝ
    intro a
    have h := ht (ι.adjoint a)
    simp only [ContinuousLinearMap.adjoint_inner_right] at h
    exact tendsto_nhds_unique h (hu.inner tendsto_const_nhds)
  exact ⟨φ ∘ ψ,v,hφ.comp hψ,ht,he.symm ▸ hu⟩

/-- F n can express the closed condition of vanishing outside the
1/(n+1)-neighborhood of the limiting body. The support characterization
in the limit is the remaining zero-extension theorem. -/
def CompactInput.of_embedding {x y : ℕ → ℕ → ℝ}
    {P : ∀ i, Pair H V (x i) (y i)} (ι : V →L[ℝ] H) (hc : IsCompactOperator ι)
    (hfix : ∀ i, (P i).embed = ι) (tests : Submodule ℝ V)
    (hinner : ∀ v ∈ tests, ∀ᶠ i in atTop, v ∈ (P i).K)
    (F : ℕ → Set H) (hF : ∀ n, IsClosed (F n))
    (houter : ∀ n, ∀ᶠ i in atTop, ∀ v ∈ (P i).Q, ι v ∈ F n)
    (hs : ∀ v, (∀ n, ι v ∈ F n) → v ∈ tests.topologicalClosure) :
    CompactInput P where
  inclusion := ι
  fixed := hfix
  tests := tests
  exhausted := hinner
  rellich := by
    rintro φ hφ w hw ⟨M,hM⟩
    obtain ⟨ψ,v,hψ,ht,hu⟩ := compact_subseq hc w hM
    refine ⟨ψ,v,hψ,hs v (fun n => (hF n).mem_of_tendsto hu ?_),ht,hu⟩
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (houter n)] with i hi
    exact hi _ (hw _)

end Polygon.Capacity
