import Polygon.OrbitActualPlateau
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Subordinate smooth cutoffs on the physical time-frequency axes

Several lifted patches may represent the same model. The finite cover
is only required on the actual compact support, independently on each
model. The labels and the chart offsets are fixed in advance. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology Set Cone
open scoped Classical ContDiff Manifold
variable {j q : ℕ}

namespace AxisPartition

abbrev Axis := ℝ × ℝ

theorem finite (K : Set Axis) (hk : IsCompact K) (U : Fin q → Set Axis)
    (hu : ∀ u, IsOpen (U u)) (hc : K ⊆ ⋃ u, U u) :
    ∃ f : Fin q → Axis → ℝ, (∀ u, ContDiff ℝ ∞ (f u)) ∧
      (∀ u, HasCompactSupport (f u)) ∧ (∀ u, tsupport (f u) ⊆ U u) ∧
      ∀ v ∈ K, ∑ u, f u v = 1 := by
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,Axis) hk.isClosed U hu hc
  obtain ⟨b,hb,hbc,_,hb'⟩ := Planar.compact_plateau hk isOpen_univ (subset_univ _)
  refine ⟨fun u v => b v * p u v,fun u => hb.mul ?_,fun u => hbc.mul_right,?_,?_⟩
  · exact contMDiff_iff_contDiff.mp (p u).contMDiff
  · exact fun u => (show tsupport (b * ⇑(p u)) ⊆ tsupport (p u) from tsupport_mul_subset_right).trans (hp u)
  intro v hv
  rw [← Finset.mul_sum,(hb' v hv).self_of_nhds,one_mul]
  simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hv

theorem labelled (K : Fin j → Set Axis) (hk : ∀ a, IsCompact (K a)) (i : Fin q → Fin j)
    (U : Fin q → Set Axis) (hu : ∀ u, IsOpen (U u))
    (hc : ∀ a, ∀ v ∈ K a, ∃ u, i u = a ∧ v ∈ U u) :
    ∃ f : Fin q → Axis → ℝ, (∀ u, ContDiff ℝ ∞ (f u)) ∧
      (∀ u, HasCompactSupport (f u)) ∧ (∀ u, tsupport (f u) ⊆ U u) ∧
      ∀ a, ∀ v ∈ K a, (∑ u, if i u = a then f u v else 0) = 1 := by
  let W (a : Fin j) (u : Fin q) := if i u = a then U u else ∅
  have hw (a u) : IsOpen (W a u) := by unfold W; split; exact hu _; exact isOpen_empty
  have hs (a) : K a ⊆ ⋃ u, W a u := by
    intro v hv
    obtain ⟨u,rfl,hu'⟩ := hc a v hv
    exact mem_iUnion.mpr ⟨u,by simp [W,hu']⟩
  choose f hf hb ht he using fun a => finite (K a) (hk a) (W a) (hw a) (hs a)
  refine ⟨fun u => f (i u) u,fun u => hf _ _,fun u => hb _ _,
    fun u => by simpa [W] using ht (i u) u,?_⟩
  intro a v hv
  refine Eq.trans ?_ (he a v hv)
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : i u = a
  · simp [h]
  rw [if_neg h]
  exact (image_eq_zero_of_notMem_tsupport (f:=f a u) (x:=v) fun h' => by simpa [W,h] using ht a u h').symm

end AxisPartition
end Polygon.Transfer.NormalForm.Sectors.Mobile
