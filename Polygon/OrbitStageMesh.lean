import Polygon.OrbitSeamTrace
import Polygon.OrbitSpatialResolvedPlan
import Polygon.OrbitSpatialRadialControl
import Polygon.OrbitHexWindowExactStrict

/-! # Simultaneous selection on an arbitrary sufficiently fine mesh

The tolerances need only be positive at each reference, with no
continuity hypothesis. All labels, supports and schedules share the
same time and space tolerance. -/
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


theorem resolve (h₅ : 5 ≤ n) (ℓ : ℝ) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab},
      4 * Y.ε ≤ ℓ → Y.ShortPair Z η → Resolved Y ℓ Z ρ η := by
  obtain ⟨a,ha,hu⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    ((uniform_reference ρ hρ).filter_mono nhdsWithin_le_nhds)).exists
  let J (S : Window.Schedule (P.n+1)) := Fin (S.degree+1) → Plane
  let U (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin n) (X : J S) :=
    if Reference P ℓ S e X ∧ a < ρ S e X then Metric.ball X (ρ S e X) else ∅
  have ho S e j : IsOpen (U S e j) := by
    unfold U
    split
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hc (S : Window.Schedule (P.n+1)) e (X : J S)
      (hx : ∀ i, X i ∈ outerRegion n (body hn hR 0) ℓ)
      (hf : TimedFlights e (elapsed P S) X) : ∃ j, X ∈ U S e j := by
    obtain ⟨V,hV,hrV,hdV⟩ := hu S e X ⟨hx,hf⟩
    exact ⟨V,by simpa [U,hV,hrV,mem_ball] using hdV⟩
  have hb := (eventually_all.mpr fun S => timed_cover h₅ (normal_data hn hR).self_of_nhds
    ℓ (elapsed P S) (U S) (ho S) (hc S)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [hb,(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with η hm hη (hpos : 0 < η) Y Z hε hs S w hw
  obtain ⟨hf,hmiss⟩ := (Finset.mem_filter.mp hw).2
  rcases hm S (Y.A.c ∘ w) (fun i => Y.away_center hε (hf i)) (Y.A.edge ∘ w) with hj|h
  · obtain ⟨j,hj⟩ := hj
    have hx := hj (Metric.mem_closedBall_self hpos.le)
    unfold U at hx hj
    split at hx
    next h =>
      rw [if_pos h] at hj
      refine ⟨j,h.1,hη.trans h.2,fun v hv => hj (mem_closedBall.mpr
        ((dist_pi_le_iff hpos.le).mpr ?_))⟩
      exact fun i => (mem_closedBall.mp (Y.fine.support _ (hv i))).trans hs.1.le
    exact hx.elim
  exact (hmiss (Y.exclude_slot hs w h)).elim

def scale (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ρ : Accuracy P) : Accuracy P :=
  fun S e X => if hx : Reference P ℓ S e X then
    min (min (Mobile.width_exists h₅ hℓ hx).choose (P.radius/2)) (ρ S e X)
    else 0

lemma scale_pos (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) :
    ∀ S e X, Reference P ℓ S e X → 0 < scale h₅ hℓ ρ S e X := by
  intro S e X hx
  rw [scale,dif_pos hx]
  exact lt_min (lt_min (Mobile.width_exists h₅ hℓ hx).choose_spec.1
    (half_pos (P.pos.trans P.short))) (hρ _ _ _ hx)

end Stage
end Polygon.Transfer.NormalForm.Sectors
