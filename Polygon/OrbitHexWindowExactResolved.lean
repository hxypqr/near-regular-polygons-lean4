import Polygon.OrbitHexWindowExactSyncTrace

/-! # Registered schedules at every sufficiently small corner radius

The radius can now also satisfy open conditions on sampled physical
curves, after the subdivision has been fixed. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

open Metric
namespace Mesh

theorem synced_pruned (Y : Mesh P) {Z : Slab} (H : Y.ClearMesh r) (hz : Confined Y.A P.radius (P.t+P.t) Z) :
    ∃ F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (F E))) ∧
      ∀ {C D : Cutoff} (_ : Away C) (_ : Surrounds D C) (x : space 6) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          Y.pruned r F Z C D x h s) := by
  obtain ⟨F,hg,hF⟩ := Y.synced_rate H
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  refine ⟨F,hg,?_⟩
  intro C D hc hd x q
  have hm := (hF b hc hd x q).add (Y.merge_rate b r F hz.captures hc hd x q)
  obtain ⟨M,hM⟩ := hm.add (Y.pruned_error r F Z hc hd.away x q)
  refine ⟨M,?_⟩
  filter_upwards [hM,Y.merged_expansion b r F hz hc hd.away x] with h hm he s hs
  have ha := hm s hs
  rw [he s hs,sub_add_sub_cancel,sub_add_sub_cancel] at ha
  exact ha


end Mesh

theorem synced_resolved (h₅ : 5 ≤ 6) (hn : 3 ≤ 6) (hR : Regular 6 R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ ρ : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin 6) →
        (Fin (S.degree+1) → Plane) → ℝ, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ δ : ℝ, 0 < δ → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)), 0 < η ∧ η < δ ∧ 4 * Y.ε ≤ r ∧
          Y.ShortPair Z η ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
          Resolved Y r Z ρ η ∧ (∀ E, Isolated E → Nonempty (Synced E (F E))) ∧
          ∀ {C D : Cutoff} (_ : Away C) (_ : Surrounds D C) (x : space 6) (q : ℝ),
            Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
              Y.pruned r F Z C D x h s) := by
  classical
  obtain ⟨P,hp,d,hd,he⟩ := double_meshes h₅ hn hR hL hδ
  refine ⟨P,hp,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds]
    with r (hr : 0 < r) hrd
  intro ρ hρ δ hδ'
  have hh := (uniform_reference ρ hρ).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨η,hη,hlη,hu⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hδ').filter_mono nhdsWithin_le_nhds).and hh)).exists
  let J (S : Window.Schedule (P.n+1)) := Fin (S.degree+1) → Plane
  let U (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin 6) (X : J S) :=
    if Reference P r S e X ∧ η < ρ S e X then Metric.ball X (ρ S e X) else ∅
  have ho S e j : IsOpen (U S e j) := by
    unfold U
    split
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hc (S : Window.Schedule (P.n+1)) e (X : J S)
      (hx : ∀ i, X i ∈ outerRegion 6 (body hn hR 0) r)
      (hf : TimedFlights e (elapsed P S) X) : ∃ j, X ∈ U S e j := by
    obtain ⟨V,hV,hrV,hdV⟩ := hu S e X ⟨hx,hf⟩
    exact ⟨V,by simpa [U,hV,hrV,mem_ball] using hdV⟩
  have hb := (eventually_all.mpr fun S => timed_cover h₅ (normal_data hn hR).self_of_nhds
    r (elapsed P S) (U S) (ho S) (hc S)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨a,ha,hl,hh'⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and hb)).exists
  obtain ⟨Y,Z,_,hY',hcd,hZ,hp',h₁,h₂,h₃,h₄⟩ := he _ (lt_min ha (by positivity : 0 < r/4))
  obtain ⟨hY,hYr⟩ := lt_min_iff.mp hY'
  have hε : 4 * Y.ε ≤ r := by linarith
  have hcl : Y.ClearMesh r := by
    intro w hw X hX i
    exact (hcd w hw X hX i).imp (fun h j => hrd.trans (h j)) (fun h j => hrd.trans (h j))
  have hsmall : Y.ShortPair Z a := ⟨hY,by linarith [min_le_left a (r/4)],by linarith [min_le_left a (r/4)],
    by linarith [min_le_left a (r/4)],by linarith [min_le_left a (r/4)]⟩
  obtain ⟨F,hg,hF⟩ := Y.synced_pruned hcl hp'
  have hmin := min_le_left a (r/4)
  refine ⟨η,Y,Z,F,hη,hlη,hε,⟨hY.trans hl,by linarith,by linarith,by linarith,by linarith⟩,
    hZ,hp',?_,hg,hF⟩
  intro S w hw
  obtain ⟨hf,hm⟩ := (Finset.mem_filter.mp hw).2
  rcases hh' S (Y.A.c ∘ w) (fun i => Y.away_center hε (hf i)) (Y.A.edge ∘ w) with hj|h
  · obtain ⟨j,hj⟩ := hj
    have hX (V : J S) (hx : ∀ i, V i ∈ Y.A.supports (w i)) : V ∈ U S (Y.A.edge ∘ w) j := by
      refine hj (Metric.mem_closedBall.mpr ((dist_pi_le_iff ha.le).mpr ?_))
      exact fun i => (Metric.mem_closedBall.mp (Y.fine.support _ (hx i))).trans hY.le
    obtain ⟨V,hV⟩ := Y.realizes hw
    unfold U at hX
    split at hX
    next h => exact ⟨j,h.1,h.2,hX⟩
    exact (hX V hV).elim
  exact (hm (Y.exclude_slot hsmall w h)).elim

end Polygon.Transfer.NormalForm.Sectors

