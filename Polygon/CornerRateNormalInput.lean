import Polygon.CornerRateNormalDisk

/-! Build NormalData from nested labelled angles and the surface
measure. The numerical moment limits, mixed-area bound and equality
case are derived fields. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles

variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {P : PlanarLaw} {n : ℕ}

/-- Purely angular and measure-theoretic data. -/
structure AngularData (P : PlanarLaw) (K : Body) where
  S : Set ℝ
  F : Fans S
  recorded : Recorded (P.measure K.pts (figure_body K)) S
  concentrated : ∀ᵐ θ ∂(P.surface K).ν, θ ∈ closure (saturate S)
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  label : ∀ k, ℝ → Fin (F.count k)
  X : ℝ → ℝ
  maxGap : ℝ
  measurable : ∀ k, Measurable (label k)
  weights : ∀ k j, law.real (label k ⁻¹' {j}) = F.gap k j / (2*π)
  bound : maxGap < π
  lengths_le : ∀ k j, F.gap k j ≤ maxGap
  limit : ∀ᵐ x ∂law, Tendsto (fun k => F.gap k (label k x)) atTop (𝓝 (X x))
  ι : Type
  a : ι → ℝ
  δ : ι → ℝ
  positive : ∀ j, 0 < δ j
  left : ∀ j, 0 ≤ a j
  right : ∀ j, a j + δ j ≤ 2*π
  disjoint : ∀ i j, i ≠ j →
    Disjoint (Ioo (a i) (a i + δ i)) (Ioo (a j) (a j + δ j))
  arcs : S = Ico 0 (2*π) \ (⋃ i, Ioo (a i) (a i + δ i))
  measure : ∀ i, law.real (Ioo (a i) (a i + δ i)) = δ i / (2*π)
  gap_val : ∀ i, ∀ᵐ x ∂law, x ∈ Ioo (a i) (a i + δ i) → X x = δ i
  outside : ∀ᵐ x ∂law, x ∉ ⋃ i, Ioo (a i) (a i + δ i) → X x = 0

namespace AngularData

variable (D : AngularData P K)

def meanCorner := (2*π/12) * (∫ x, ratio (D.X x) + 1 ∂D.law)

lemma bridge_limit : Tendsto (fun k => 2*π * ∑ j,
    (ratio (D.F.gap k j) - 1/ratio (D.F.gap k j))/24) atTop (𝓝 D.meanCorner) := by
  haveI := D.prob
  have hd (k j) : D.F.gap k j ∈ Icc 0 D.maxGap :=
    ⟨((D.F.order k).gap j).1.le,D.lengths_le k j⟩
  have hf : ContinuousOn (fun d => ratio d + 1) (Icc 0 D.maxGap) :=
    (continuousOn_ratio D.bound).add continuousOn_const
  apply ((weighted_convergence D.measurable D.weights hd D.limit hf).const_mul (2*π/12)).congr
  intro i
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [gap_heat ((D.F.order i).gap j).2]
  ring

def normals (hm : MixedEquality) : NormalData K where
  law := D.law
  prob := D.prob
  count := D.F.count
  lengths := D.F.gap
  label := D.label
  X := D.X
  maxGap := D.maxGap
  measurable := D.measurable
  weights := D.weights
  bound := D.bound
  lengths_pos k j := ⟨((D.F.order k).gap j).1,D.lengths_le k j⟩
  limit := D.limit
  W := area D.F.tangentBody
  V := perimeter K / 2
  B := D.meanCorner
  bridge := D.bridge_limit
  disk := D.F.disk_limit
  mixed := by
    have h := P.minkowski (figure_body K) (figure_body D.F.tangentBody)
    rw [D.F.mixed_perimeter P K D.concentrated] at h
    unfold area
    linarith only [h]
  support := by ring
  ι := D.ι
  a := D.a
  δ := D.δ
  normalsSet := D.S
  positive := D.positive
  left := D.left
  right := D.right
  disjoint := D.disjoint
  arcs := D.arcs
  measure := D.measure
  gap_val := D.gap_val
  outside := D.outside
  equalCase := by
    intro h
    apply D.F.homothetic K hm
    rw [D.F.mixed_perimeter P K D.concentrated]
    linarith only [h]

def stages (hm : MixedEquality) : Stages (D.normals hm) where
  angle := D.F.angle
  order := D.F.order
  nested := D.F.nested
  dense := D.F.dense

end AngularData

def geometry_of_angles (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (P : PlanarLaw) (hm : MixedEquality)
    (D : ∀ Q, AngularData P Q) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (h : ClassicalPolygon) : Geometry n K Ω :=
  geometry_of_area_law hn hK L (fun Q => (D Q).normals hm)
    (fun Q => (D Q).stages hm) P (fun Q => (D Q).recorded) hc ht h

end Polygon.CornerRate
