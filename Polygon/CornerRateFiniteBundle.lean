import Polygon.CornerRatePolyTests

/-! Finite tests for the boundary integral. The only integrands in
the assumed identity are finite maxima of linear forms. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X : Set Plane} {K : Body}

lemma finite_support (s : Finset Plane) (hs : s.Nonempty) (θ : ℝ) :
    support (convexHull ℝ (↑s : Set Plane)) θ = s.sup' hs (fun x => face θ x) := by
  let b := s.sup' hs (fun x => face θ x)
  have h : (↑s : Set Plane) ⊆ {x | face θ x ≤ b} := fun x hx =>
    Finset.le_sup' (fun x => face θ x) hx
  have hu := convexHull_min h (convex_halfSpace_le (face θ).isLinear b)
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hs (fun x => face θ x)
    exact ⟨x,subset_convexHull ℝ _ hx,he.symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hu hx

structure BoundaryFormula (X : Set Plane) where
  μ : Measure (Plane × ℝ)
  finite : IsFiniteMeasure μ
  points : μ.map Prod.fst = multiplicity X •
    ((Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier X))
  contact : ∀ᵐ z ∂μ, z.1 ∈ X ∧ face z.2 z.1 = support X z.2
  tests : ∀ (s : Finset Plane) (hs : s.Nonempty),
    (∫ z, s.sup' hs (fun x => face z.2 x) ∂μ) = crossArea X (convexHull ℝ (↑s : Set Plane))

def BoundaryFormula.bundle (D : BoundaryFormula X) (hX : Figure X) : NormalBundle X where
  μ := D.μ
  finite := D.finite
  points := D.points
  contact := D.contact
  formula Y hY := by
    haveI := D.finite
    apply finite_test_extension hX hY
    intro s hs hn
    have hf : hs.toFinset.Nonempty := by
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,hs.mem_toFinset.mpr hx⟩
    have ht := D.tests hs.toFinset hf
    simp_rw [← finite_support] at ht
    simpa using ht

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}

/-- Finite support tests suffice for the intrinsic geometry of every competitor. -/
def finite_bundle_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (D : ∀ X, Figure X → BoundaryFormula X) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (h : ClassicalPolygon) : Geometry n K Ω :=
  bundle_geometry hn hK L (fun X hx => (D X hx).bundle hx) hc ht h

end Polygon.CornerRate
