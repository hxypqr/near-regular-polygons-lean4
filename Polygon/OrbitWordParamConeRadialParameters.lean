import Polygon.OrbitWordParamConeRadialStretch
import Polygon.OrbitSpatialRadialTests
import Polygon.OrbitHexWaveSommerfeldMixedRadial

/-! # Reading the actual slot parameters in logarithmic line coordinates -/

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

variable {j : Fin N} {ε δ : ℝ}

namespace Beam
open Shear Shear.Billiard Angular

variable {x y : Plane} {K : Body} {z : space N}

lemma radial_parameters (A : Beam N) (G : Tail.Fan.NormalData K z)
    (hd : Tail.Fan.delta z A.edge ≤ π/2) (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) :
    ∃ δ ∈ Ioc (0:ℝ) (π/2), ∃ α ∈ Ioo (0:ℝ) (π-δ), ∃ β ∈ Ioo (0:ℝ) (π-δ),
      ∀ (W : Slab) (d h p T : ℝ),
        (∀ t : ℝ, A.actual W z (Radial.point (point (A.edge+1) z) x (Radial.tick d t)) y h p T =
          W.radialPair δ α β (Radial.radius d (point (A.edge+1) z) x t)
            (dist y (point (A.edge+1) z)) h p T) ∧
        (∀ t : ℝ, A.actual W z x (Radial.point (point (A.edge+1) z) y (Radial.tick d t)) h p T =
          W.radialPair δ α β (Radial.radius d (point (A.edge+1) z) y t)
            (dist x (point (A.edge+1) z)) h p T) := by
  have hu := (in_sector G A.edge x).mp (interior_mono (body_sector G A.edge) hx)
  have hv := (in_sector G A.edge y).mp (interior_mono (body_sector G A.edge) hy)
  have hδ := G.gap A.edge
  refine ⟨_,⟨hδ.1,hd⟩,_,(CornerRate.Sector.azimuth_data hδ hu).2.1,
    _,(CornerRate.Sector.azimuth_data hδ hv).2.1,?_⟩
  intro W d h p T
  exact ⟨fun t => A.actual_left W G hx hy (exp_pos (Radial.tick d t)) h p T,
    fun t => A.actual_right W G hx hy (exp_pos (Radial.tick d t)) h p T⟩

lemma focus_parameters (h₅ : 5 ≤ N) (j : Fin N) (l : List (Fin N)) (x b : Plane)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ η ∧ ∀ z ∈ closedBall (0:space N) d,
      ∀ u ∈ closedBall x d, ∀ v ∈ closedBall b d,
        point (j+1) z ∈ closedBall (tip (j+1)) η ∧
        dist u (point (j+1) z) ∈ closedBall (dist x (tip (j+1))) η ∧
        Path.iso z l v ∈ closedBall (Path.iso 0 l b) η ∧ Tail.Fan.delta z j ≤ π/2 := by
  have h₃ : 3 ≤ N := by omega
  let p := ((0:space N),x,b)
  have hc : ContinuousAt (fun w : space N × Plane × Plane => point (j+1) w.1) p :=
    (point_smooth (n:=N) (j+1)).continuousAt.comp (x:=p) (f:=Prod.fst) continuousAt_fst
  have hd : ContinuousAt (fun w : space N × Plane × Plane => dist w.2.1 (point (j+1) w.1)) p :=
    continuousAt_snd.fst.dist hc
  have hi := (iso_joint h₃ x b l).continuousAt
  have hδ := (delta_continuous h₃ j).comp (x:=p) continuousAt_fst
  have hu := (hc.tendsto.eventually (closedBall_mem_nhds _ hη)).and
    ((hd.tendsto.eventually (closedBall_mem_nhds _ hη)).and
      ((hi.tendsto.eventually (closedBall_mem_nhds _ hη)).and
        (hδ.tendsto.eventually (eventually_le_nhds (obtuse_zero h₅ j)))))
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨min d η,lt_min hd hη,min_le_right ..,fun z hz a ha b' hb => ?_⟩
  apply hs (a:=(z,a,b'))
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  exact ⟨(mem_closedBall.mp hz).trans (min_le_left ..),
    (mem_closedBall.mp ha).trans (min_le_left ..),(mem_closedBall.mp hb).trans (min_le_left ..)⟩

end Beam
end Polygon.Transfer.NormalForm.Sectors
