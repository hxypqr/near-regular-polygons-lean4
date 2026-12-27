import Polygon.OrbitLowSmooth
import Polygon.OrbitLowTriangle

/-! # The square test with two geometric and five actual splitting rows

Geometric coefficients use the same short marked arcs as the triangle.
Smoothness of the squared half-gap is automatic. Analyticity of the
centred mean suffices for the projection onto indecomposables. -/
noncomputable section
namespace Polygon
namespace OrbitFactor.Low
open Real Set Filter Topology Module OrbitMark CornerRate Erosion Transfer Square

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ] {L : Law Ξ} {a C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}

def splitRows (w w' : Fin 3 → ℝ) : Set Square.Row :=
  {evenRow (splittingL 1 3 / stretch 1 3),
   evenRow (splittingL 2 4 / stretch 2 4),
   evenRow (splittingL 1 5 / stretch 1 5),
   oddRow (Kmixed 1 2 / off (1:ℕ) (2:ℕ)) w,
   oddRow (Kmixed 1 4 / off (1:ℕ) (4:ℕ)) w'}

def SquareInput (L : Law Ξ) (hn : 3 ≤ n) (hR : Regular n R)
    (A : Invariants n ι) (a C : ℝ) : Prop :=
  ∃ (D : Directions ↥(space n) ι n) (e : Square.Row ≃ₗ[ℝ] OrbitFactor.Row ι)
    (l : ℝ) (p : Fin 5 → ℝ) (w w' : Fin 3 → ℝ) (u v : ℝ),
    Computes A D ∧ (∀ i, Nonempty (Straight L hn hR (D.dir i) a C)) ∧
    e Square.areaRow = u • areaRow D hn hR ∧
    e (perimeterRow l p) = v • lengthRow D hn hR ∧
    ∀ r ∈ splitRows w w', ∃ (i : ℕ) (c : ℝ), Doublet R i ∧
      AnalyticAt ℝ (centre hn hR i) 0 ∧
        e r = c • A.presentationMap.project (Wave.jet n (splitting hn hR i))

set_option maxHeartbeats 1000000 in
theorem SquareInput.generation {A : Invariants n ι} (H : SquareInput L hn hR A a C)
    (ht : n = 4) (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (B : Motion L) (ha : 0 < a) (ha' : 0.30 < a^2) (Z : Tail.Contours hn hR J) :
    Generation (S.fullRow A) n := by
  obtain ⟨D,e,l,p,w,w',u,v,hD,hT,hu,hv,h⟩ := H
  obtain ⟨h₁,h₂,_⟩ := geom_mem D A hD S hf B ha ha' (fun i => Classical.choice (hT i))
  let Q := Submodule.span ℝ (S.fullRow A '' Ioi 0)
  refine (congrArg (Generation (S.fullRow A)) ht).mpr (.square e l p w w' ?_)
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · rw [hu]
    exact Q.smul_mem _ h₁
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · rw [hv]
    exact Q.smul_mem _ h₂
  obtain ⟨i,c,hi,hc,he⟩ := h r hr
  have hs := (smooth_splitting Z.disks.estimates i hi).of_le
    (show (n : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
  rw [he]
  exact Q.smul_mem c (splitting_mem Z S A i hi hc hs)

end OrbitFactor.Low
end Polygon
