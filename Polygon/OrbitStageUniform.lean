import Polygon.OrbitStageChoice
import Polygon.OrbitSeamCriteria

/-! # Passing from individual radii to a single prescribed mesh

The condition supplied at each configuration may depend on the
configuration and the edge labels. There is no lower bound required
on the infimum of the individual tolerances. -/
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


abbrev Test (P : Subdivision hn hR L) :=
  ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin n) →
    (Fin (S.degree+1) → Plane) → ℝ → Prop

theorem select (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (T : Test P)
    (ht : ∀ S e X, Reference P ℓ S e X → ∀ᶠ d in 𝓝[>] (0:ℝ), T S e X d) :
    ∃ ρ : Accuracy P, (∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) ∧
    (∀ S e X, Reference P ℓ S e X → ∀ d ∈ Ioc 0 (ρ S e X), T S e X d) ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab},
      4 * Y.ε ≤ ℓ → Y.ShortPair Z η → Ready Y Z ℓ η ρ := by
  have hh (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin n)
      (X : Fin (S.degree+1) → Plane) :
      ∃ a : ℝ, 0 < a ∧ (Reference P ℓ S e X → ∀ d ∈ Ioc 0 a, T S e X d) := by
    by_cases hx : Reference P ℓ S e X
    · obtain ⟨a,ha,h⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_nhdsWithin_iff.mp
        (ht S e X hx))
      refine ⟨a,ha,fun _ d hd => h ?_ hd.1⟩
      rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg hd.1.le]
      exact hd.2
    exact ⟨1,one_pos,fun x => (hx x).elim⟩
  choose ρ hρ hs using hh
  exact ⟨ρ,fun S e X _ => hρ S e X,hs,ready h₅ hℓ ρ (fun S e X _ => hρ S e X)⟩

variable {ρ : Accuracy P} [NeZero m] {B : CircuitFamily n m k} {P' : Subdivision hn hR B.L}
    (G : Tuned B P' ℓ η)

lemma Spot.test (A : Spot Y Z ℓ η ρ S w) {T : Test P}
    (h : ∀ S e X, Reference P ℓ S e X → ∀ d ∈ Ioc 0 (ρ S e X), T S e X d) :
    T S (Y.A.edge ∘ w) A.center A.d :=
  h S _ A.center A.reference _ ⟨(Y.positive.trans A.short.1).trans A.margin,A.space⟩

lemma Spot.small (A : Spot Y Z ℓ η ρ S w) : Y.ShortPair Z A.d :=
  A.short.relax A.margin.le

lemma tuned_band {ρ : Accuracy P'} {S : Window.Schedule (P'.n+1)} {w : G.Y.SlotWord S}
    (A : Spot G.Y G.Z ℓ η ρ S w) :
    Mesh.InBand (adjusted B G.hc) G.D A.d :=
  Mesh.InBand.mono G.band A.margin.le

theorem tuned (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (T : Test P')
    (ht : ∀ S e X, Reference P' ℓ S e X → ∀ᶠ d in 𝓝[>] (0:ℝ), T S e X d) :
    ∃ ρ : Accuracy P', (∀ S e X, Reference P' ℓ S e X → ∀ d ∈ Ioc 0 (ρ S e X), T S e X d) ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ G : Tuned B P' ℓ η, Ready G.Y G.Z ℓ η ρ := by
  obtain ⟨ρ,_,hρ,hr⟩ := select h₅ hℓ T ht
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with η hh G
  exact hh G.scale G.short

end Stage
end Polygon.Transfer.NormalForm.Sectors
