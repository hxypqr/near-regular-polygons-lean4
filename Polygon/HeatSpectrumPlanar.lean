import Polygon.HeatSpectrumCanonical

/-! # Fixed spectrum from the planar rank criterion -/
noncomputable section
namespace Polygon
open Filter Topology MeasureTheory Real Set Module OrbitMark
open OrbitFactor CornerRate Erosion Clusters Capacity Hinge.Tent

variable {n : ℕ} [NeZero n] {R : Body}
variable {Ω E V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] CornerRate.Construction.realSpace CornerRate.Construction.realBorel CornerRate.pathSpace CornerRate.pathBorel


set_option maxHeartbeats 2000000 in
theorem planar_fixed (hn : 3 ≤ n) (hR : Regular n R)
    (poly : ClassicalPolygon)
    (hjets : RankInput hn hR)
    (g : ℕ → Boundary R → ℝ) (symm : Side.Symmetry hn hR g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : SeriesInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (hc : ∀ j, Continuous (g j))
    {D : Excursion μ (Chord.slope n) E} (P : Joint D V)
    (kernel : SideKernel.Values P (Side.folding hn hR symm) q)
    (h₀ : ∀ x, g 0 x = 1)
    {σ : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (lead : Tendsto (fun x => σ x / x^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d))
    (wedge : Wedge.Formula P ((n:ℝ)/(n-2:ℝ))) :
    FixedSpectrum n R := by
  let ν := (n:ℝ)/(n-2:ℝ)
  have hν : 1 < ν := SideKernel.corner_order hn
  let B := Construction.standardMotion CornerRate.Kernel.heat_diagonal
  let shape := Construction.standardGeometry hn hR CornerRate.Kernel.heat_diagonal poly
  let fold := Side.folding hn hR symm
  obtain ⟨a₀,a₁,η,h₁,h₂,hη,hη',density⟩ := SideKernel.density_of_trace hd he lead
  have small := wedge.small hν hη'
  have h₃ := Wedge.constant_pos hν
  obtain ⟨M,hM,hg⟩ := kernel.power hn hR hq hc density h₁ small hν hη hη'
  have hp : 0 ≤ 1+ν := by linarith
  have growth := growth_of_power hc (eigen_nonneg R) hp hM.le hg
  have hj : ∀ᶠ t in 𝓝[>] (0:ℝ), Hinge.Corner fold.profile
      (a₀*SideKernel.seed R/a₁) (Wedge.constant ν/a₀) ν η t := by
    filter_upwards [self_mem_nhdsWithin,Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)]
      with t ht ht'
    exact kernel.corner hn hR growth hc h₀ h₁ h₂ h₃ hη hη' density small ht ht'.2
  have bridge := kernel.bridge hn hR hq hc growth
    (div_pos (mul_pos h₁ (SideKernel.seed_pos R)) h₂) (div_pos h₃ h₁) hν hη hj
  let H := physicalHeat hn hR
  have hjets' := hjets.generation (Tail.marked_estimates hn hR).expansion poly
    (Tail.marked_contours hn hR)
  exact canonical_fixed (G := DihedralGroup n) (V := ↥(space n)) hn hR
    shape (H.chart hR B) hjets' (H.coordinates hR B)
    (DihedralGroup.card (n := n)) (orthogonal n) (MarkedHeat.basis ↥(space n))
    H.polynomial (physical_covers hn hR) (Dihedral.invariants hn).invariant (Dihedral.invariants hn).degrees
    g (fun p => Side.radial n p.val) q D.X (proj.hinge rfl hq) hc hp hM.le hg fold bridge

end Polygon

