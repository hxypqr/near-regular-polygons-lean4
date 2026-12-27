import Polygon.OrbitHexWaveSommerfeldMixedTwins

/-! Uniform geometric estimates used when passing from a neighborhood
of three samples to the angular response test. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

open CornerRate

lemma radial_azimuth {z : space N} {K : Body} (G : Tail.Fan.NormalData K z)
    (j : Fin N) {x : Plane} (hx : x ∈ interior K.pts) :
    Sector.azimuth (centerFrame z j x) ∈ Ioo 0 (π - Tail.Fan.delta z j) := by
  have he := (in_sector G j x).mp (interior_mono (body_sector G j) hx)
  exact (Sector.azimuth_data (G.gap j) he).2.1

structure RadialGate (j : Fin N) (d ε : ℝ) : Prop where
  size : d ≤ ε
  center : ∀ z ∈ closedBall (0:space N) d, point (j+1) z ∈ closedBall (tip (j+1)) ε
  angle : ∀ z ∈ closedBall (0:space N) d, Tail.Fan.delta z j ∈ Ioc (0:ℝ) (π/2)
  radius : ∀ z ∈ closedBall (0:space N) d, ∀ x y : Plane, x ∈ closedBall y d →
    dist x (point (j+1) z) ∈ closedBall (dist y (tip (j+1))) ε

theorem radial_gate (h₅ : 5 ≤ N) (j : Fin N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝 0, RadialGate j d ε := by
  have ha : ∀ᶠ z in 𝓝 (0:space N), point (j+1) z ∈ closedBall (tip (j+1)) (ε/2) :=
    (point_smooth (n:=N) (j+1)).continuousAt.eventually (closedBall_mem_nhds _ (half_pos hε))
  obtain ⟨b,hb,he⟩ := nhds_basis_closedBall.mem_iff.mp (ha.and (eventually_obtuse h₅))
  filter_upwards [eventually_lt_nhds hb,eventually_lt_nhds (half_pos hε)] with a ha' hv
  refine ⟨hv.le.trans (half_le_self hε.le),?_,?_,?_⟩
  · intro z hz
    exact closedBall_subset_closedBall (half_le_self hε.le)
      (he (closedBall_subset_closedBall ha'.le hz)).1
  · intro z hz
    have ht := (he (closedBall_subset_closedBall ha'.le hz)).2 j
    exact ⟨ht.1,ht.2.le⟩
  intro z hz x y hx
  have ht := (he (closedBall_subset_closedBall ha'.le hz)).1
  rw [mem_closedBall]
  exact (dist_dist_dist_le _ _ _ _).trans
    ((add_le_add ((mem_closedBall.mp hx).trans hv.le) (mem_closedBall.mp ht)).trans_eq
      (add_halves ε))

end Polygon.Transfer.NormalForm.Sectors

