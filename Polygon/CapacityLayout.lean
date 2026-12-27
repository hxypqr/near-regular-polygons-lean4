import Polygon.CapacityFold

/-! Disintegration over the open edges of the reference polygon.
Only geometric charts and the complementary set of vertices are given.
The side measures are constructed from the ambient boundary law. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set

variable {Y : Type*} [MeasurableSpace Y] {n : ℕ} {s : Y → ℝ}

/-- Coordinates on the disjoint open sides. The inverse identity is
only needed on each individual side. -/
structure Layout (n : ℕ) (s : Y → ℝ) where
  sides : Fin n → Set Y
  measurable : ∀ i, MeasurableSet (sides i)
  disjoint : Pairwise (fun i j => Disjoint (sides i) (sides j))
  vertices : ∀ y ∉ ⋃ i, sides i, s y = 0
  γ : Fin n → ℝ → Y
  parametrization : ∀ i, Measurable (γ i)
  folds : ∀ i, ∀ x ∈ Ioo (0:ℝ) 1, s (γ i x) = Side.fold x
  coord : Fin n → Y → ℝ
  reads : ∀ i, Measurable (coord i)
  inside : ∀ i, ∀ y ∈ sides i, coord i y ∈ Ioo (0:ℝ) 1
  inverse : ∀ i, ∀ y ∈ sides i, γ i (coord i y) = y

namespace Layout
variable (L : Layout n s)

include L in
lemma measurable_map : Measurable s := by
  have hfold : Continuous Side.fold := continuous_id.min (continuous_const.sub continuous_id)
  have he : s = fun y => ∑ i, (L.sides i).indicator (Side.fold ∘ L.coord i) y := by
    funext y
    by_cases hy : y ∈ ⋃ i, L.sides i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      rw [Finset.sum_eq_single i,indicator_of_mem hi,Function.comp_apply,
        ← L.folds _ _ (L.inside i y hi),L.inverse i y hi]
      · intro j _ hji
        exact indicator_of_notMem (fun hj => disjoint_left.mp (L.disjoint hji) hj hi) _
      · simp
    rw [L.vertices _ hy]
    exact (Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun hi => hy (mem_iUnion.mpr ⟨i,hi⟩)) _).symm
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (hfold.measurable.comp (L.reads i)).indicator (L.measurable i)

def vertex (ν : Measure Y) := ν.restrict (⋃ i, L.sides i)ᶜ

def law (ν : Measure Y) (i : Fin n) := (ν.restrict (L.sides i)).map (L.coord i)

theorem zero (ν : Measure Y) : ∀ᵐ y ∂L.vertex ν, s y = 0 := by
  filter_upwards [ae_restrict_mem (MeasurableSet.iUnion L.measurable).compl] with y hy
  exact L.vertices _ hy

lemma interior_law (ν : Measure Y) (i : Fin n) :
    (L.law ν i).restrict (Ioo 0 1) = L.law ν i := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [law,ae_map_iff (p := fun x => x ∈ Ioo (0:ℝ) 1) (L.reads i).aemeasurable measurableSet_Ioo]
  filter_upwards [ae_restrict_mem (L.measurable i)] with y hy
  exact L.inside _ _ hy

lemma back (ν : Measure Y) (i : Fin n) :
    ((L.law ν i).restrict (Ioo 0 1)).map (L.γ i) = ν.restrict (L.sides i) := by
  rw [L.interior_law,law,Measure.map_map (L.parametrization i) (L.reads i)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (L.measurable i)] with y hy
  exact L.inverse _ _ hy

theorem decompose (ν : Measure Y) :
    ν = L.vertex ν + ∑ i, ((L.law ν i).restrict (Ioo 0 1)).map (L.γ i) := by
  simp_rw [L.back]
  rw [vertex,← Measure.sum_fintype,← Measure.restrict_iUnion L.disjoint L.measurable]
  exact (Measure.restrict_compl_add_restrict (MeasurableSet.iUnion L.measurable)).symm

theorem test {Ω : Type*} [MeasurableSpace Ω] {b : Y → Ω} {μ : Measure Ω}
    (hb : MeasurableEmbedding b) (hs : ∀ᵐ a ∂μ, a ∈ range b) (i : Fin n)
    {χ : ℝ → ℝ} (hc : Continuous χ) {t : Ω → ℝ}
    (he : ∀ y, t (b y) = (L.sides i).indicator (χ ∘ L.coord i) y) :
    (∫ y, (t y)^2 ∂μ) = ∫ x in Ioo 0 1, (χ x)^2 ∂(L.law (μ.comap b) i) := by
  rw [L.interior_law,law,integral_map (f := fun x => (χ x)^2) (L.reads i).aemeasurable (hc.pow 2).aestronglyMeasurable,
    ← integral_indicator (L.measurable i)]
  have heq (y) : (L.sides i).indicator (fun a => (χ (L.coord i a))^2) y = (t (b y))^2 := by
    rw [he]
    by_cases hy : y ∈ L.sides i <;> simp [hy]
  simp_rw [heq]
  rw [← hb.integral_map (fun a => (t a)^2),hb.map_comap,Measure.restrict_eq_self_of_ae_mem hs]

end Layout
end Polygon.Capacity
