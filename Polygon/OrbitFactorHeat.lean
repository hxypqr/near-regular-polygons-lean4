import Polygon.OrbitFactor
import Polygon.OrbitFactorBody
import Polygon.OrbitFactorDirections
import Polygon.MarkedHeat

/-! # From marked Taylor coefficients to the canonical heat chart

The finite spectral sums here are the Dirichlet sums of the actual
vertex hull. The hypotheses concern their Taylor series on the marked
space only. Analytic factors and the passage to their derivatives in
invariant coordinates are consequences.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology OrbitMark OrbitMetric MeasureTheory

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ]

def finiteTrace (hn : 3 ≤ n) (hR : Regular n R) (H : ℕ) (t : ℝ) (x : space n) : ℝ :=
  firstHeat (body hn hR x) t (gapCutoff R H)

theorem trace_inv (H : ℕ) (t : ℝ) (g : DihedralGroup n) (x : space n) :
    finiteTrace hn hR H t (action n g x) = finiteTrace hn hR H t x :=
  (first_congr (body_congr hn hR x g) t _).symm

structure MarkedSeries (hn : 3 ≤ n) (hR : Regular n R) where
  partialSeries : ℕ → ℝ → FormalMultilinearSeries ℝ ↥(space n) ℝ
  fullSeries : ℝ → FormalMultilinearSeries ℝ ↥(space n) ℝ
  expansion : ∀ H t, 0 < t →
    HasFPowerSeriesAt (finiteTrace hn hR H t) (partialSeries H t) 0
  convergence : ∀ t, 0 < t → ∀ k ≤ n, ∀ x,
    Tendsto (fun H => partialSeries H t k (fun _ => x)) atTop
      (𝓝 (fullSeries t k (fun _ => x)))

structure Invariants (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] where
  p : ι → space n → ℝ
  generates : Generates (V:=↥(space n)) (G:=DihedralGroup n) (action n) p
  invariant : ∀ i g x, p i (action n g x) = p i x
  degrees : Degrees (V:=↥(space n)) p n
  projection : Projection (V:=↥(space n)) p

namespace MarkedSeries
variable (S : MarkedSeries hn hR) (A : Invariants n ι)

def partialRow (H : ℕ) (t : ℝ) : Row ι :=
  A.projection.project (jet n (S.partialSeries H t))

def fullRow (t : ℝ) : Row ι :=
  A.projection.project (jet n (S.fullSeries t))

theorem row_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun H => S.partialRow A H t) atTop (𝓝 (S.fullRow A t)) :=
  A.projection.limit (S.convergence t ht)

theorem finite_directions :
    ∃ d : Directions ↥(space n) ι n,
      (∀ H t, S.partialRow A H t = d.row (S.partialSeries H t)) ∧
      (∀ t, S.fullRow A t = d.row (S.fullSeries t)) := by
  obtain ⟨d,h⟩ := A.projection.directions n
  exact ⟨d,fun _ _ => h _,fun _ => h _⟩

set_option maxHeartbeats 1200000 in
theorem analytic_factor (H : ℕ) (t : ℝ) :
    ∃ F : (ι → ℝ) → ℝ, 0 < t → AnalyticAt ℝ F 0 ∧
      HasStrictFDerivAt F (S.partialRow A H t) 0 ∧
      ∃ r > 0, ∀ P, NGon n P → gap P R < r →
        firstHeat P t (gapCutoff R H) = F (coord hn R A.p P) := by
  by_cases ht : 0 < t
  · obtain ⟨F,hF,he⟩ := factor (V:=↥(space n)) (G:=DihedralGroup n)
      A.generates A.invariant (S.expansion H t ht).analyticAt
      (fun g => Eventually.of_forall (trace_inv H t g))
    refine ⟨F,fun _ => ⟨hF,A.projection.derivative A.generates.1 A.degrees
      (S.expansion H t ht) hF he,?_⟩⟩
    obtain ⟨r,hr,hh⟩ := close_mark hn hR he
    refine ⟨min r (marking hn hR).r, lt_min hr (marking hn hR).pos,?_⟩
    intro P hp hd
    obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
    exact (first_congr (body_realize hn hR hp hd₂) _ _).trans (hh P hp hd₁)
  · exact ⟨0,fun h => (ht h).elim⟩

def representative (H : ℕ) (t : ℝ) : (ι → ℝ) → ℝ :=
  (S.analytic_factor A H t).choose

def marked {L : Erosion.Law Ξ} (arcs : HeatArcs L n ι (S.fullRow A)) :
    MarkedHeat hn R ι L where
  p := A.p
  polynomial := A.generates.1
  F := S.representative A
  A := S.partialRow A
  a := S.fullRow A
  factor H t ht := ((S.analytic_factor A H t).choose_spec ht).2.2
  smooth H t ht := ((S.analytic_factor A H t).choose_spec ht).2.1
  limit _ ht v := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
    (S.row_limit A ht)
  arcs := arcs

end MarkedSeries
end OrbitFactor
end Polygon
