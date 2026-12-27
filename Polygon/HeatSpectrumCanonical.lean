import Polygon.HeatSpectrumFixed
import Polygon.TwoModeCompactness

/-! # Cutoff independent of the exponent for the physical chart -/
noncomputable section
namespace Polygon
open MeasureTheory Filter Topology Real Clusters Capacity Module
variable {n : ℕ} {R : Body} {E V G ι I Ω Ξ : Type} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]


variable [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [Fintype G] [Fintype I]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ρ : G →* (V →ₗ[ℝ] V)}


theorem canonical_fixed [Fintype ι]
    (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : HeatChart n R E) (hjets : Generation D.a n)
    (A : Orbit.Coordinates ρ (D.atlas hn hR) ι) (hcard : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (b : Basis I ℝ (Dual ℝ V))
    (hp : ∀ i, A.p i ∈ OrbitMetric.polys V)
    (ht : ∀ a : OrbitMetric.Index G I,
      OrbitMetric.generator ρ b a ∈ Algebra.adjoin ℝ (Set.range A.p))
    (hi : ∀ i g z, A.p i (ρ g z) = A.p i z) (hd : OrbitMetric.Degrees A.p n)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (proj : PDEInputs (D.atlas hn hR) g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp' : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s) (bridge : Hinge.Bridge ν X q fold.profile)
    : FixedSpectrum n R := by
  obtain ⟨G'⟩ := A.estimate hcard ho (OrbitMetric.generates_of_packets ρ b hp ht) hi hd
  let B := (D.atlas hn hR).chart hjets
  have S := variationalFacts Trials.exists_admissible strict_unconditional
  have growth := growth_of_power hc (eigen_nonneg R) hp' hC hg
  have limits := boundary_limits_rotated proj.rotated growth
    (fun h => Selection.spectral_continuity scaled_inclusion h) (first_gap R)
  have shifts := shift_data_of_hinge_cuts B limits growth (eigen_nonneg R) (fun _ h => heat_summable R h)
    bridge (fold.side growth hc)
  have cuts := cut_limits_of_shifts B S (D.whole hn hR)
    (fun _ h => Selection.spectral_continuity scaled_inclusion h) shifts
  let geom := geometry_of_sectors B (first_gap R) G' (proj.sectorData hn)
  exact fixed_spectrum hn hR S (two_mode_inputs R).compact shape.coefficients B cuts geom
    (fun _ h => finite_spectrum hn hR S (two_mode_inputs R).compact shape.coefficients B cuts geom h)

end Polygon

