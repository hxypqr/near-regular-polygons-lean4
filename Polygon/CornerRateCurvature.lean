import Polygon.CornerRateTaylor

/-! Differential input for erosion. Right second derivatives on
each piece and continuity across the transitions suffice for the
finite-scale comparisons and the exact spectral argument. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {N : NormalData K} {n : ℕ} {H : Set Plane}

def erodedArea (K : Body) (H : Set Plane) (s : ℝ) :=
  volume.real (erode K.pts s H)

lemma erodedArea_zero (K : Body) (h0 : 0 ∈ H) : erodedArea K H 0 = area K := by
  have he : erode K.pts 0 H = K.pts := by
    ext x
    constructor
    · exact fun h => by simpa using h 0 h0
    exact fun h y _ => by simpa using h
  rw [erodedArea,he,area]

/-- Deterministic differential facts. The intermediate direction
sets represent actual erosions. No convergence of normals, comparison
of finite differences, or estimates uniform in the body are assumed. -/
structure Curvature (N : NormalData K) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  total : ν.real univ = perimeter K
  minimal : Essential K N.normalsSet
  derivatives : ∀ H, IsCompact H → 0 ∈ H → ∀ s, 0 < s →
    (interior (erode K.pts s H)).Nonempty →
    ∃ v : ℝ → ℝ, ContinuousOn (erodedArea K H) (Icc 0 s) ∧ ContinuousOn v (Icc 0 s) ∧
      v 0 = -surfaceIntegral ν H ∧
      (∀ u ∈ Ioo 0 s, HasDerivAt (erodedArea K H) (v u) u) ∧
      ∀ u ∈ Ico 0 s, ∃ T : Set ℝ,
        erode K.pts u H =
          {x | ∀ t ∈ T, face t x ≤ support K.pts t - u * support H t} ∧
        HasDerivWithinAt v (2*volume.real (normalOuter T H)) (Ici u) u

def Curvature.variation (D : Curvature N) : Variation N where
  ν := D.ν
  finite := D.finite
  total := D.total
  minimal := D.minimal
  compare := by
    intro H hc h0 s hs hi
    obtain ⟨v,hf,hv,hv0,h₁,h₂⟩ := D.derivatives H hc h0 s hs hi
    obtain ⟨u,hu,w,hw,h⟩ := second_order_points hs hf hv h₁
    obtain ⟨U,_,hU⟩ := h₂ u hu
    obtain ⟨W,hrep,hW⟩ := h₂ w hw
    obtain ⟨hl,hr⟩ := h _ _ hU hW
    have he : firstOrder K D.ν H s = erodedArea K H s - erodedArea K H 0 - s*v 0 := by
      rw [firstOrder,← hull K.convex,erodedArea_zero K h0,hv0,mul_neg,sub_neg_eq_add]
      rfl
    rw [he]
    exact ⟨(mul_nonneg (sq_nonneg _) measureReal_nonneg).trans hl,w,⟨hw.1,hw.2.le⟩,W,hrep,hr⟩

def geometry_of_curvature (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (F : ∀ P, Stages (normals P))
    (D : ∀ P, Curvature (normals P))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (h : ClassicalPolygon) : Geometry n K Ω :=
  geometry_of_variation hn hK L normals F (fun P => (D P).variation) hc ht h

end Polygon.CornerRate
