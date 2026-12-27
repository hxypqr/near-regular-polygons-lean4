import Polygon.TailFanTiling
import Polygon.TailFanDisjoint
import Polygon.TailFanSupport

/-! # Unconditional tilings and splitting of the two real forms -/
noncomputable section
namespace Polygon.Tail.Fan
open OrbitMark OrbitFactor Physical Selection Filter Topology Set
variable {n : ℕ} [NeZero n] {R : Body}

theorem tilings (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n), Tiling (body hn hR p) (moved p) := by
  filter_upwards [body_actual hn hR,oriented hn,support hn] with p hp ha hb
  exact tiled hn p hp ha hb (disjoint hn (displaced p) ha hb)

theorem partitions (hn : 3 ≤ n) (hR : Regular n R) :
    Partitions R (cell (n:=n)) ∧
      ∀ᶠ p in 𝓝 (0 : space n), Partitions (body hn hR p) (moved p) :=
  ⟨(initial hn hR (tilings hn hR)).forms,(tilings hn hR).mono (fun _ h => h.forms)⟩

lemma cell_hull (v : Fin n → Plane) (hv : ∑ i, v i = 0) (i : Fin n) :
    convexHull ℝ ({0,v i,v (i+1)} : Set Plane) ⊆ convexHull ℝ (range v) := by
  have hz : (0:Plane) ∈ convexHull ℝ (range v) := by
    have h : ∑ j, (n:ℝ)⁻¹ • v j ∈ convexHull ℝ (range v) := by
      apply (convex_convexHull ℝ _).sum_mem
      · intros; positivity
      · simp [NeZero.ne n]
      · exact fun j _ => subset_convexHull ℝ _ (mem_range_self j)
    rwa [← Finset.smul_sum,hv,smul_zero] at h
  apply convexHull_min _ (convex_convexHull ℝ _)
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨hz,subset_convexHull ℝ _ (mem_range_self _),subset_convexHull ℝ _ (mem_range_self _)⟩

lemma cover_eq (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n), (body hn hR p).pts = ⋃ i, moved p i := by
  filter_upwards [tilings hn hR,body_actual hn hR] with p ht hp
  refine Subset.antisymm ht.cover ?_
  rw [hp]
  exact iUnion_subset (cell_hull (displaced p) (centered hn p))

lemma image_body (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ T : Plane ≃ Plane,
      (∀ i : Fin n, ∀ x ∈ cell i, T x = forward p i x) →
      T '' R.pts = (body hn hR p).pts := by
  have he : R.pts = ⋃ i : Fin n, cell i := by
    refine Subset.antisymm (initial hn hR (tilings hn hR)).cover ?_
    rw [hR.2]
    exact iUnion_subset (cell_hull (vertex n) (vertex_sum hn))
  filter_upwards [cover_eq hn hR] with p hp T hT
  rw [hp,he,Set.image_iUnion]
  exact iUnion_congr fun i => (Set.image_congr (hT i)).trans (image hn p i)

end Polygon.Tail.Fan
