import Polygon.ClusterShift
import Polygon.ClusterTrace

/-! # Grouping an ordered spectrum into complete multiplicity blocks -/

noncomputable section
namespace Polygon.Clusters
open Real Filter Finset
open scoped Topology

def level (z : ℕ → ℝ) (j : ℕ) : Set.range z := ⟨z j,j,rfl⟩

def levels (z : ℕ → ℝ) (m : ℕ) := (range m).image (level z)

def fibre (z : ℕ → ℝ) (m : ℕ) (Λ : Set.range z) :=
  (range m).filter fun j => level z j = Λ

/-- Convergence of the shift of a whole cluster, with no ordering of
the individual perturbations at the common limiting eigenvalue. -/
def ShiftLimit (x y : ℕ → ℕ → ℝ) (B : ℕ → ℝ) (z : ℕ → ℝ) (w : Set.range z → ℝ) : Prop :=
  ∀ (Λ : Set.range z) (J : Finset ℕ), (∀ j, j ∈ J ↔ z j = Λ.val) →
    Tendsto (fun i => (∑ j ∈ J, (y i j - x i j))/B i) atTop (𝓝 (w Λ))

/-- This is the coefficient of one level in the normalized trace response. -/
def response {z : ℕ → ℝ} (w : Set.range z → ℝ) (t : ℝ) (Λ : Set.range z) : ℝ :=
  4*π*t^2 * exp (-t*Λ.val) * w Λ

variable {z : ℕ → ℝ} {x y : ℕ → ℕ → ℝ} {B : ℕ → ℝ} {w : Set.range z → ℝ}
  {m : ℕ} {H : ℝ}

lemma levels_tendsto (z : ℕ → ℝ) : Tendsto (levels z) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun _ _ h => image_mono (level z) (range_mono h)) ?_
  rintro ⟨_,j,rfl⟩
  exact ⟨j+1, mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩⟩

lemma fibre_exact (hm : ∀ j, j < m ↔ z j ≤ H) (Λ : Set.range z) (hΛ : Λ ∈ levels z m) :
    ∀ j, j ∈ fibre z m Λ ↔ z j = Λ.val := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hΛ
  intro j
  rw [fibre,mem_filter,mem_range,hm]
  refine ⟨fun h => congrArg Subtype.val h.2,fun h => ?_⟩
  exact ⟨h.symm ▸ (hm k).mp (mem_range.mp hk), Subtype.ext h⟩

lemma cut_levels (z u v : ℕ → ℝ) (b t : ℝ) (m : ℕ) :
    cut u v b t m = ∑ Λ ∈ levels z m, cluster u v b t (fibre z m Λ) := by
  unfold cut cluster fibre levels
  rw [← sum_div, ← mul_sum, sum_fiberwise_of_maps_to
    (s := range m) (g := level z) (fun _ hj => mem_image_of_mem _ hj)]

theorem cut_limit (hB : ∀ i, 0 < B i) (hxy : ∀ i j, x i j ≤ y i j)
    (hx : ∀ j, Tendsto (fun i => x i j) atTop (𝓝 (z j)))
    (hy : ∀ j, Tendsto (fun i => y i j) atTop (𝓝 (z j)))
    (hw : ShiftLimit x y B z w) (hm : ∀ j, j < m ↔ z j ≤ H) (t : ℝ) :
    Tendsto (fun i => cut (x i) (y i) (B i) t m) atTop
      (𝓝 (∑ Λ ∈ levels z m, response w t Λ)) := by
  simp_rw [cut_levels z]
  refine tendsto_finsetSum _ fun Λ hΛ => ?_
  have he := fibre_exact hm Λ hΛ
  exact cluster_limit hB hxy
    (fun j hj => ((he j).mp hj) ▸ hx j)
    (fun j hj => ((he j).mp hj) ▸ hy j)
    (hw Λ _ he) t

end Polygon.Clusters
