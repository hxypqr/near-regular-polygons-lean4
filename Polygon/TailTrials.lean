import Polygon.TailRealChange

/-! Smooth compactly supported functions detect density of both projections
of a relation between the energy spaces. -/
noncomputable section
namespace Polygon.Tail.Physical
open Capacity.Dirichlet Set Metric
variable {K : Body}

def trial (v : H K) : Prop := realize K v.val ∈ Strict.tests K

lemma trials_dense {V : Type} (i : V → H K)
    (hi : ∀ u : H K, trial u → ∃ v, i v = u) : DenseRange i := by
  intro x
  have hx : x.val ∈ closure (trials K K : Set (space K)) := by
    change x.val ∈ (trials K K).topologicalClosure
    rw [dense (Set.Subset.refl _)]
    exact x.property
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hw' : w ∈ domain K K := by
    rw [← dense (Set.Subset.refl _)]
    exact (trials K K).le_topologicalClosure hw
  exact ⟨⟨w,hw'⟩,hi _ hw,hd⟩

end Polygon.Tail.Physical
