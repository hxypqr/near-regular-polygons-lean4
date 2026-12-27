import Polygon.OrbitCoincideSeparate
import Polygon.OrbitCoincideArc

/-! # Physical trajectories admit a common resolving sampling scale -/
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




theorem separating [NeZero m] (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    (B : CircuitFamily n m k) [Fact (0 < B.L)] :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR B.L, P.t+P.t < d →
      ∀ {ℓ T} (A : PhysicalSamples B P ℓ T), Separates P (fun i => AddCircle.liftIoc B.L 0 (A.route i)) := by
  by_cases h : ∃ (σ : ℝ) (f : Fin k → ℝ → Plane), ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i)
  · obtain ⟨σ,f,hf⟩ := h
    obtain ⟨d,hd,hs⟩ := resolve_family hn hR (fun i => AddCircle.liftIoc B.L 0 (f i))
      (fun i => AddCircle.liftIoc_zero_continuous ((hf i).chain.start.trans (hf i).chain.finish.symm)
        (hf i).chain.continuous.continuousOn) (fun i => path_arc h₅ hR (hf i))
    refine ⟨d,hd,fun P hp {ℓ T} A => ?_⟩
    have he : A.route = f := funext fun i => unique (A.physical i) (hf i)
    rw [he]
    exact fun {_ _} B => hs P hp B
  exact ⟨1,one_pos,fun _ _ {_ _} A => (h ⟨_,_,A.physical⟩).elim⟩

open Hexagon Hexagon.Physical

theorem separating_hex (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12) [Fact (0 < baseLength (trials j))] :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR (baseLength (trials j)), P.t+P.t < d →
      ∀ {ℓ T} (A : HexSamples P ℓ T),
        Separates P (fun i => AddCircle.liftIoc (baseLength (trials j)) 0 (A.route i)) := by
  obtain ⟨g,hg⟩ := HexCurve.family_curves hR j
  obtain ⟨d,hd,hs⟩ := resolve_family hn hR (fun i => AddCircle.liftIoc (baseLength (trials j)) 0 (g i))
    (fun i => AddCircle.liftIoc_zero_continuous ((hg i).chain.start.trans (hg i).chain.finish.symm)
      (hg i).chain.continuous.continuousOn) (fun i => hex_arc hR (hg i))
  refine ⟨d,hd,fun P hp {ℓ T} A => ?_⟩
  have he : A.route = g := funext fun i => (A.physical i).unique (hg i)
  rw [he]
  exact fun {_ _} B => hs P hp B

end Stage
end Polygon.Transfer.NormalForm.Sectors
