import Polygon.OrbitRouteMovingAperture

/-! # A common coarse mesh controlling the moving even partitions

The localization statements hold simultaneously for both physical times
and every schedule. For each sufficiently small mark, `F.place z hz`
gives a mesh with even gates, the same midpoints and apertures, and
no additional words. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Metric Set OrbitMark OrbitFactor Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
variable {n : ℕ} [NeZero n] {R : Body} {L : ℝ}

theorem mobile_simultaneous_meshes (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (J : Window.Schedule (P.n+1) → Type)
        (U : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin n) →
          J S → Set (Fin (S.degree+1) → Plane)),
        (∀ S e j, IsOpen (U S e j)) →
        (∀ (S : Window.Schedule (P.n+1)) e (x : Fin (S.degree+1) → Plane),
          (∀ i, x i ∈ outerRegion n (body hn hR 0) r) →
          TimedFlights e (elapsed P S) x → ∃ j, x ∈ U S e j) →
        ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab), 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧
          Y.ClearMesh r ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
          localizedCover Y r Z J U ∧ Nonempty (Mobile Y Z) := by
  classical
  obtain ⟨P,hp,r,hr,he⟩ := mobile_double_meshes h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro J U ho hc η hη
  have hb := (eventually_all.mpr fun S => timed_cover h₅ (normal_data hn hR).self_of_nhds
    r (elapsed P S) (U S) (ho S) (hc S)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨a,ha,hl,hu⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and hb)).exists
  obtain ⟨Y,Z,hε,hsmall,hc,hZ,hp',hm⟩ := he a ha
  obtain ⟨hY,h₁,h₂,h₃,h₄⟩ := hsmall
  refine ⟨Y,Z,hε,⟨hY.trans hl,by linarith,by linarith,by linarith,by linarith⟩,hc,hZ,hp',?_,hm⟩
  intro S w hw
  obtain ⟨hf,hm'⟩ := (Finset.mem_filter.mp hw).2
  rcases hu S (Y.A.c ∘ w) (fun i => Y.away_center hε (hf i)) (Y.A.edge ∘ w) with hj|h
  · obtain ⟨j,hj⟩ := hj
    refine ⟨j,fun X hx => hj (mem_closedBall.mpr ((dist_pi_le_iff ha.le).mpr ?_))⟩
    exact fun i => (mem_closedBall.mp (Y.fine.support _ (hx i))).trans hY.le
  exact (hm' (Y.exclude_slot (η:=a) ⟨hY,h₁,h₂,h₃,h₄⟩ w h)).elim

end Polygon.Transfer.NormalForm.Sectors

