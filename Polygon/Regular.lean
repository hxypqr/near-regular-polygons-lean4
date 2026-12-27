import Polygon.Tangential
import Polygon.AngleLimit
import Polygon.AngleSupport

/-! Identification of a convex body isospectral to the regular reference.
For exact spectra one can take the heat limit for a single body. The stronger
uniform three-scale estimate of Section 10 is not required for this route. -/
noncomputable section
open Filter Topology MeasureTheory Real
namespace Polygon
open Angles

def area (K : Body) : ℝ := volume.real K.pts
def perimeter (K : Body) : ℝ :=
  (Measure.hausdorffMeasure 1).real (frontier K.pts)

def scaled (K : Body) (s : ℝ) := U K (s^2 / 2)
def slope (K : Body) (s : ℝ) := (area K - scaled K s) / s
def corner (K : Body) (s : ℝ) :=
  (scaled K s - area K + Real.sqrt (π/8)*s*perimeter K) / s^2

/-- Input from the normal-gap distribution, mixed area and erosion.
The saturation implication contains only geometric data. -/
structure NormalData (K : Body) where
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  /-- Approximating finite sets of normals and the random angular gap. -/
  count : ℕ → ℕ
  lengths : ∀ i, Fin (count i) → ℝ
  label : ∀ i, ℝ → Fin (count i)
  X : ℝ → ℝ
  maxGap : ℝ
  measurable : ∀ i, Measurable (label i)
  weights : ∀ i j, law.real (label i ⁻¹' {j}) = lengths i j / (2*π)
  bound : maxGap < π
  lengths_pos : ∀ i j, 0 < lengths i j ∧ lengths i j ≤ maxGap
  limit : ∀ᵐ x ∂law, Tendsto (fun i => lengths i (label i x)) atTop (𝓝 (X x))
  W : ℝ
  V : ℝ
  B : ℝ
  bridge : Tendsto (fun i => 2*π * ∑ j,
    (ratio (lengths i j) - 1/ratio (lengths i j))/24) atTop (𝓝 B)
  disk : Tendsto (fun i => ∑ j, Real.tan (lengths i j/2)) atTop (𝓝 W)
  mixed : area K * W ≤ V^2
  support : 2 * V = perimeter K
  /-- Complementary intervals of the closed normal support after cutting at a support point. -/
  ι : Type
  a : ι → ℝ
  δ : ι → ℝ
  normalsSet : Set ℝ
  positive : ∀ j, 0 < δ j
  left : ∀ j, 0 ≤ a j
  right : ∀ j, a j + δ j ≤ 2*π
  disjoint : ∀ i j, i ≠ j →
    Disjoint (Set.Ioo (a i) (a i + δ i)) (Set.Ioo (a j) (a j + δ j))
  arcs : normalsSet = Set.Ico 0 (2*π) \ (⋃ i, Set.Ioo (a i) (a i + δ i))
  measure : ∀ i, law.real (Set.Ioo (a i) (a i + δ i)) = δ i / (2*π)
  gap_val : ∀ i, ∀ᵐ x ∂law, x ∈ Set.Ioo (a i) (a i + δ i) → X x = δ i
  outside : ∀ᵐ x ∂law, x ∉ ⋃ i, Set.Ioo (a i) (a i + δ i) → X x = 0
  /-- Geometric equality case of the mixed-area inequality. -/
  equalCase : V^2 = area K * W → Tangential.Homothetic K normalsSet

structure ErosionInputs (n : ℕ) (R : Body) where
  normals : ∀ K : Body, NormalData K
  ratio : perimeter R ^ 2 / (4 * area R) = (n:ℝ) * tan (π/n)
  linear : ∀ K, Tendsto (slope K) (𝓝[>] 0) (𝓝 (Real.sqrt (π/8)*perimeter K))
  upper : ∀ K, ∀ b : ℝ, (normals K).B < b → ∀ᶠ s in 𝓝[>] (0:ℝ), corner K s < b
  quad : Tendsto (corner R) (𝓝[>] 0) (𝓝 ((2*π/12)*(target n + 1)))

theorem area_pos (K : Body) : 0 < area K :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos (μ := volume) K.inside).trans_le (measure_mono interior_subset)).ne'
    K.compact.measure_lt_top.ne

theorem ErosionInputs.leading {n : ℕ} {R : Body} (D : ErosionInputs n R) (K : Body) :
    Tendsto (scaled K) (𝓝[>] 0) (𝓝 (area K)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (ht.mul (D.linear K)).const_sub (area K)
  rw [zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [slope,mul_div_cancel₀ _ hs'.ne',sub_sub_cancel]

theorem regular_unique {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    (D : ErosionInputs n R) (K : Body) (he : eigen K = eigen R) : Congruent K R := by
  have hs : scaled K = scaled R := by
    funext s
    simp only [scaled, U, heat, he]
  have ha : area K = area R :=
    tendsto_nhds_unique (D.leading K) (by rw [hs]; exact D.leading R)
  have hl : slope K = slope R := by unfold slope; rw [ha, hs]
  have hp : perimeter K = perimeter R := by
    have h := D.linear K
    rw [hl] at h
    exact mul_left_cancel₀ (by positivity : Real.sqrt (π/8) ≠ 0)
      (tendsto_nhds_unique h (D.linear R))
  have hc : corner K = corner R := by unfold corner; rw [ha, hs, hp]
  let N := D.normals K
  haveI : IsProbabilityMeasure N.law := N.prob
  have hm : 2*π * ((target n+1)/12) ≤ N.B := by
    have ht := D.quad
    rw [← hc] at ht
    by_contra! h
    rw [show (2*π/12)*(target n + 1) = 2*π*((target n+1)/12) by ring] at ht
    obtain ⟨b, hb, hb'⟩ := exists_between h
    obtain ⟨s, h1, h2⟩ := ((D.upper K b hb).and (ht.eventually (lt_mem_nhds hb'))).exists
    exact (not_lt_of_ge h1.le) h2
  have hiso : perimeter K ^ 2 / (4 * area K) = (n:ℝ) * tan (π/n) := by
    rw [ha, hp, D.ratio]
  obtain ⟨hx, hb, hw⟩ := limit_formulas N.measurable N.weights N.bound N.lengths_pos
    N.limit N.bridge N.disk
  obtain ⟨_, hv, _, heq⟩ := limit_rigidity (X := fun x => Angles.ratio (N.X x)) hn hx
    hb hm hw (ha.symm ▸ (area_pos R)) N.mixed N.support hiso
  obtain ⟨hlen, _, hf, hcount⟩ := regular_gaps
    (E := fun i => Set.Ioo (N.a i) (N.a i + N.δ i)) hn N.positive
    (fun _ => measurableSet_Ioo) N.disjoint N.measure
    (fun i => by
      filter_upwards [N.gap_val i] with x h hx'
      exact congrArg Angles.ratio (h hx'))
    (by
      filter_upwards [N.outside] with x h hx'
      simp [Angles.ratio, h hx']) heq
  have heq' := N.equalCase hv
  rw [support_of_equal_gaps (by omega : 0 < n) hf hcount hlen N.left N.right N.disjoint N.arcs] at heq'
  exact Tangential.rigidity hn hR (area_pos R) ha heq'

end Polygon
