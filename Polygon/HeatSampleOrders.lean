import Polygon.HeatSampleMetric
import Polygon.HeatSampleAlmost
import Polygon.RegularInverse
import Polygon.OrbitSquareDimension

/-! # Heat stability with specified numbers of observations

The generic assertion is for Lebesgue measure on the tuple of observation
times. For the two smallest orders we can also use a basis of the entire
row space, which has strictly fewer elements than the generic bound. -/
noncomputable section
namespace Polygon
open Set MeasureTheory OrbitFactor CornerRate Filter
variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι]

namespace HeatSample

theorem basis_detects (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    {m : ℕ} (hm : Module.finrank ℝ (Row ι) = m) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo u v) ∧
      Detects A ((Tail.marked_estimates hn hR).marked.fullRow A ∘ t) := by
  obtain ⟨t,ht,hi,_,he⟩ := JetSpan.select_basis hm
    (restrict_span gen.span (fun _ h => time_analytic hn hR A h) hu hv)
  refine ⟨t,hi,ht,?_⟩
  intro x hx _ h
  obtain ⟨j,hj⟩ := span_detects _ he x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  exact hj (h j)

theorem basis_heat (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    {m : ℕ} (hm : Module.finrank ℝ (Row ι) = m) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo u v) ∧
      LocalHeat n R t (1/(n:ℝ)) := by
  obtain ⟨t,hi,ht,hd⟩ := basis_detects hn hR A gen hm hu hv
  exact ⟨t,hi,ht,local_heat hn hR A t (fun i => hu.trans_lt (ht i).1) hd⟩

theorem generic (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n) :
    ∀ᵐ t : Fin (4*n-7) → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → LocalHeat n R t (1/(n:ℝ))) := by
  filter_upwards [ae_secants hn A (fun _ ht => time_analytic hn hR A ht) gen.span,
    ae_injective (4*n-7)] with t hh hi
  exact ⟨hi,fun ht => local_heat hn hR A t ht (hh ht)⟩

end HeatSample

theorem triangle_heat_three (hR : Regular 3 R) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    ∃ t : Fin 3 → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo u v) ∧
      LocalHeat 3 R t (1/3) := by
  simpa using HeatSample.basis_heat (by decide : 3 ≤ 3) hR (Dihedral.invariants (by decide))
    (triangle_generation hR Sector.classical_polygon) (selected_triangle_dimension _) hu hv

theorem square_heat_seven (hR : Regular 4 R) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    ∃ t : Fin 7 → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo u v) ∧
      LocalHeat 4 R t (1/4) := by
  simpa using HeatSample.basis_heat (by decide : 3 ≤ 4) hR (Dihedral.invariants (by decide))
    (square_generation hR) (selected_square_dimension _) hu hv

theorem rank_heat_generic (hn : 3 ≤ n) (hR : Regular n R) (h : RankInput hn hR) :
    ∀ᵐ t : Fin (4*n-7) → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → LocalHeat n R t (1/(n:ℝ))) :=
  HeatSample.generic hn hR (Dihedral.invariants hn)
    (h.generation (Tail.marked_estimates hn hR).expansion Sector.classical_polygon
      (Tail.marked_contours hn hR))

end Polygon
