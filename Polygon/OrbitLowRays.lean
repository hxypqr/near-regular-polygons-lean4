import Polygon.OrbitLowTriangle

/-! # Arbitrarily small marked directions for geometric rank tests

The projection can be recovered using straight segments inside any
prescribed neighbourhood. The reconstruction works at once for all
series, including non-invariant ones. -/
noncomputable section
namespace Polygon
namespace OrbitFactor.Low
open Filter Topology OrbitMark CornerRate Erosion

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ] {L : Law Ξ} {a C : ℝ}

theorem short (A : Invariants n ι) (q : space n → Prop)
    (hq : ∀ᶠ x in 𝓝 (0:space n), q x) :
    ∃ D : Directions ↥(space n) ι n, Computes A D ∧ (∀ i, q (D.dir i)) := by
  obtain ⟨D,hd⟩ := A.projection.directions n
  have hlim (i : Fin D.count) :
      Tendsto (fun r : ℝ => r • D.dir i) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun r : ℝ => r • D.dir i) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hpos.and (eventually_all.mpr fun i => (hlim i).eventually hq)).exists
  exact ⟨D.shorter r,fun P => (hd P).trans (D.row_shorter hr P).symm,hr'⟩

theorem triangle_of_geometry (A : Invariants n ι)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C))
    (hd : Module.finrank ℝ (Row ι) = 3)
    (hg : ∀ D : Directions ↥(space n) ι n, Computes A D →
      ∀ T : ∀ i, Straight L hn hR (D.dir i) a C,
      Submodule.span ℝ ({lengthRow D hn hR,areaRow D hn hR,angleRow D T} : Set (Row ι)) = ⊤) :
    TriangleInput L hn hR A a C := by
  obtain ⟨D,hD,h⟩ := short A _ hs
  let T := fun i => Classical.choice (h i)
  exact ⟨hd,D,hD,T,hg D hD T⟩

end OrbitFactor.Low
end Polygon
