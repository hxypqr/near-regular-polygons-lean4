import Polygon.SeriesInverse
import Polygon.OrbitWordFormula
import Polygon.TailMarked
import Polygon.OrbitLowReal
import Polygon.OrbitSquareRank
import Polygon.OrbitTriangleSpan
import Polygon.OrbitHexEntryData
import Polygon.BridgeGrowth
import Polygon.BridgeDensity
import Polygon.BridgeWedge
import Polygon.TailArcReal
import Polygon.CapacitySeriesInputs
import Polygon.CapacityCanonicalFold

/-! # Finite determination and stability from planar and side data

The Brownian heat diagonal, planar area measures and the perimeter
formula are constructed internally. The heat arcs use the cyclic supporting
lines of the actual hull and the common cutoff 11/20.
The marked heat series and the convergence of spectral coefficients are
proved for the physical moving domains by the triangular change of variables.
Physical boundary charts supply the cutting data. The positive-height wedge formula supplies a
small-level bound, and the reciprocal-time estimate controls the normal
derivative quotients on the entire folded side. -/
noncomputable section
namespace Polygon
open Filter Topology MeasureTheory Real Set Module OrbitMark
open OrbitFactor CornerRate Erosion Clusters Capacity Hinge.Tent

variable {n : ℕ} [NeZero n] {R : Body}
variable {Ω E V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] CornerRate.Construction.realSpace CornerRate.Construction.realBorel CornerRate.pathSpace CornerRate.pathBorel

lemma marked_cut_pos : (0 : ℝ) < 11/20 := by norm_num
lemma marked_cut_margin : (0.30 : ℝ) < ((11:ℝ)/20)^2 := by norm_num

/-- Both low-order ranks have been derived. Only hexagon and
general diffractive data remain among the rank inputs. -/
structure RankInput (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  hexagon : n = 6 → Hexagon.Concrete.EntryData hn hR (Dihedral.invariants hn)
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem RankInput.triangle (hR : Regular 3 R) : RankInput (by decide) hR :=
  ⟨by simp,by omega⟩

theorem RankInput.square (hR : Regular 4 R) : RankInput (by decide) hR :=
  ⟨by simp,by omega⟩

theorem RankInput.generation {hn : 3 ≤ n} {hR : Regular n R}
    {S : MarkedSeries hn hR} (h : RankInput hn hR)
    (hf : S.FullExpansion) (poly : ClassicalPolygon)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {J : space n →L[ℝ] W} (Z : Tail.Contours hn hR J) :
    Generation (S.fullRow (Dihedral.invariants hn)) n := by
  let B := Construction.standardMotion CornerRate.Kernel.heat_diagonal
  by_cases ht : n = 3
  · subst n
    exact (Low.triangle_inputs hR poly (Dihedral.invariants hn)).generation
      rfl S hf B marked_cut_pos marked_cut_margin
  by_cases h₄ : n = 4
  · subst n
    exact (Quad.Weighted.square_rows hn hR (Dihedral.invariants hn)).generation rfl S hf B
      marked_cut_pos marked_cut_margin Z
  by_cases h₆ : n = 6
  · exact (h.hexagon h₆).generation h₆ Z S
  exact (h.general (by omega) h₆).generation Z S (by omega) h₆

/-- Actual triangle rank. Only the classical polygon heat coefficient is needed. -/
theorem triangle_generation (hR : Regular 3 R) (poly : ClassicalPolygon) :
    Generation ((Tail.marked_estimates (by decide) hR).marked.fullRow
      (Dihedral.invariants (n := 3) (by decide))) 3 :=
  (RankInput.triangle hR).generation (Tail.marked_estimates (by decide) hR).expansion
    poly (Tail.marked_contours (by decide) hR)

/-- The square rank is unconditional for the variational Dirichlet spectrum. -/
theorem square_generation (hR : Regular 4 R) :
    Generation ((Tail.marked_estimates (by decide) hR).marked.fullRow
      (Dihedral.invariants (n := 4) (by decide))) 4 :=
  (Quad.Weighted.square_rows (by decide) hR (Dihedral.invariants (by decide))).generation
    rfl (Tail.marked_estimates (by decide) hR).marked
    (Tail.marked_estimates (by decide) hR).expansion
    (Construction.standardMotion CornerRate.Kernel.heat_diagonal)
    marked_cut_pos marked_cut_margin (Tail.marked_contours (by decide) hR)

def physicalHeat (hn : 3 ≤ n) (hR : Regular n R) :
    MarkedHeat hn R (Dihedral.selected hn)
      (Construction.standardLaw CornerRate.Kernel.heat_diagonal) :=
  sliceHeat (Tail.marked_estimates hn hR).marked (Tail.marked_estimates hn hR).expansion
    marked_cut_pos marked_cut_margin (Tail.marked_arcs hn hR)

theorem physical_covers (hn : 3 ≤ n) (hR : Regular n R) :
    (physicalHeat hn hR).Covers :=
  slice_covers (Tail.marked_estimates hn hR).marked (Tail.marked_estimates hn hR).expansion
    marked_cut_pos marked_cut_margin (Tail.marked_arcs hn hR)

set_option maxHeartbeats 1500000 in
theorem planar_inverse (hn : 3 ≤ n) (hR : Regular n R)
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
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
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
  exact series_inverse hn hR B shape (Tail.marked_estimates hn hR).marked (Tail.marked_estimates hn hR).expansion
    marked_cut_pos marked_cut_margin (Tail.marked_arcs hn hR)
    (hjets.generation (Tail.marked_estimates hn hR).expansion poly
      (Tail.marked_contours hn hR))
    g (fun p => Side.radial n p.val) q hq (proj.hinge rfl hq) hc hp hM.le hg fold P kernel
    (div_pos (mul_pos h₁ (SideKernel.seed_pos R)) h₂) (div_pos h₃ h₁) hν hη hj

end Polygon
