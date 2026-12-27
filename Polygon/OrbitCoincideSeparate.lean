import Polygon.OrbitCoincideFocus

/-! # One sampling threshold for any two points of any finite family -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

variable [Fact (0 < L)]


theorem resolve_family (hn : 3 ≤ n) (hR : Regular n R) (F : Fin k → AddCircle L → Plane)
    (hc : ∀ i, Continuous (F i)) (ha : ∀ i, Arc (F i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR L, P.t+P.t < d → Separates P F := by
  let Q (i j : Fin k) (U : Set (AddCircle L × AddCircle L)) :=
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ P : Subdivision hn hR L, P.t+P.t < d →
      ∀ {E : Finset (Fin (P.n+1))} {S : Window.Schedule (P.n+1)} (A : Synced E S)
      (z : AddCircle L × AddCircle L), z ∈ U →
      (∀ l, F i (z.1 + ↑(((A.sites l).val.val:ℝ)*P.t)) = F j (z.2 + ↑(((A.sites l).val.val:ℝ)*P.t))) →
        ∀ u, F i (z.1+u) = F j (z.2+u)
  have hQ (i j : Fin k) : Q i j univ := by
    apply isCompact_univ.induction_on (p:=Q i j)
    · exact Eventually.of_forall fun _ _ _ {_ _} _ z hz => (notMem_empty z hz).elim
    · intro U V hUV h
      exact h.mono fun _ hd P hp {_ _} A z hz => hd P hp A z (hUV hz)
    · intro U V hU hV
      filter_upwards [hU,hV] with d hd hd' P hp E S A z hz
      rcases hz with hz|hz
      · exact hd P hp A z hz
      exact hd' P hp A z hz
    rintro ⟨x,y⟩ _
    obtain ⟨U,hU,v,hv,d,hd,h⟩ := resolve_local (hc i) (hc j) (ha i) x y
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,?_⟩
    filter_upwards [eventually_lt_nhds hd] with ε hε P hp E S A z hz he
    obtain ⟨l,hl⟩ := sample_near A hv
    exact h z hz _ (hl.trans_lt (hp.trans hε)) (he l)
  have hu := eventually_all.mpr fun i => eventually_all.mpr (hQ i)
  obtain ⟨d,hd,hd'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,hd,fun P hp {_ _} A i j x y => hd' i j P hp A (x,y) (mem_univ _)⟩

end Stage
end Polygon.Transfer.NormalForm.Sectors
