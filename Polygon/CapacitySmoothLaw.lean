import Polygon.CapacitySmoothFrames

/-! Weak laws along arbitrary subsequences are determined by the smooth tests. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters
open scoped Topology ContDiff

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ} {R : Body} {K : ℕ → Body}
    {b : Boundary R → Ω}

theorem SmoothFrames.graphs {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (S : SmoothFrames hn hR F D b q) (hb : MeasurableEmbedding b)
    (hq : Hinge.Weight q) {Λ : ℝ} (hΛ : Tendsto (fun i => x i 0) atTop (𝓝 Λ))
    (e : ∀ i, 0 < (P i).energy 0) (φ : ℕ → ℕ) (μ : ProbabilityMeasure Ω)
    (hφ : StrictMono φ) (hw : LawsConverge D e φ μ)
    (hs : ∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) :
    GraphCut n (fun p => radial n p.val) q ((μ : Measure Ω).comap b) := by
  have hw' : LawsConverge (C := C.subseq hφ) D (fun i => e (φ i)) id μ := hw
  exact ((S.measured hb hs).subseq hφ).graphs hb hs hq hw' (hΛ.comp hφ.tendsto_atTop)

end Polygon.Capacity
