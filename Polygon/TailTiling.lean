import Polygon.Basic

/-! # Integration on a finite convex tiling
Overlaps of closed tiles do not matter, even when a common edge has
positive length. All interfaces belong to a finite union of null sets. -/
noncomputable section
namespace Polygon.Tail.Physical
open MeasureTheory Filter Set
variable {n : ℕ} {K : Body} {s : Fin n → Set Plane}

structure Tiling (K : Body) (s : Fin n → Set Plane) : Prop where
  convex : ∀ i, Convex ℝ (s i)
  closed : ∀ i, IsClosed (s i)
  cover : K.pts ⊆ ⋃ i, s i
  disjoint : Pairwise fun i j => Disjoint (interior (s i)) (interior (s j))

lemma Tiling.integral (h : Tiling K s) {f : Plane → ℝ} (hf : Integrable f)
    (h0 : ∀ᵐ x ∂volume, x ∉ K.pts → f x = 0) :
    ∫ x, f x = ∑ i, ∫ x in s i, f x := by
  classical
  have ha : ∀ᵐ x ∂volume, ∀ i, x ∈ s i → x ∈ interior (s i) := by
    apply ae_all_iff.mpr
    intro i
    have hz : ∀ᵐ x ∂volume, x ∉ frontier (s i) := by
      simpa only [ae_iff,not_not,setOf_mem_eq] using (h.convex i).addHaar_frontier volume
    filter_upwards [hz] with x hx hxi
    exact by_contra fun h' => hx ⟨subset_closure hxi,h'⟩
  have he : f =ᵐ[volume] fun x => ∑ i, (s i).indicator f x := by
    filter_upwards [ha,h0] with x hx hz
    by_cases hk : x ∈ K.pts
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover hk)
      rw [Finset.sum_eq_single i,indicator_of_mem hi]
      · intro j _ hne
        exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (h.disjoint hne)
          (hx j hj) (hx i hi)) f
      · simp
    · simp [indicator,hz hk]
  rw [integral_congr_ae he,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_indicator (h.closed i).measurableSet
  · exact fun i _ => hf.indicator (h.closed i).measurableSet

end Polygon.Tail.Physical
