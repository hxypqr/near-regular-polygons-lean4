import Polygon.OrbitSpatialWaveTubeL2
import Polygon.OrbitSpatialWaveTube

/-! # The forcing is supported in the moving annulus -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {x ξ p : Plane} {r t : ℝ}

lemma Windowed.source_vanish {w : Windowed} (d : Data)
    (ha : ContDiff ℝ ∞ (w.a t)) {a : ℂ}
    (he : w.a t =ᶠ[𝓝 p] fun _ => a) (hb : w.b t p = 0) (hc : w.c t p = 0) :
    w.source d t p = 0 := by
  obtain ⟨h₁,h₂⟩ := spatial_locally_constant he
  have hl : lapC (w.a t) p = 0 := by
    rw [lapC,Pi.add_apply,spatial_second ha,spatial_second ha,h₂]
    simp
  simp [Windowed.source,hc,hb,hl,crossTerm,spatial,h₁]

lemma tube_source_inner (d : Data) (hr : 0 < r) (hp : dist p (center x ξ t) < r/4) :
    (tube x ξ r hr).source d t p = 0 := by
  obtain ⟨_,hb,hc⟩ := tube_inner x ξ hr t hp
  apply Windowed.source_vanish d (tube_smooth x ξ hr t) (a:=1) _ hb hc
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hp)] with z hz
  exact (tube_inner x ξ hr t (mem_ball.mp hz)).1

lemma tube_source_outer (d : Data) (hr : 0 < r) (hp : r < dist p (center x ξ t)) :
    (tube x ξ r hr).source d t p = 0 := by
  obtain ⟨_,hb,hc⟩ := tube_zero_out x ξ hr t (fun h => hp.not_ge (mem_ball.mp h).le)
  apply Windowed.source_vanish d (tube_smooth x ξ hr t) (a:=0) _ hb hc
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
    (show p ∈ (closedBall (center x ξ t) r)ᶜ from fun h => hp.not_ge (mem_closedBall.mp h))]
      with z hz
  exact (tube_zero_out x ξ hr t (fun h => hz (ball_subset_closedBall h))).1

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

