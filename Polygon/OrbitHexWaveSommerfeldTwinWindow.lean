import Polygon.OrbitHexWaveSommerfeldRadialGate
import Polygon.OrbitSpatialRadialTwins

/-! A simultaneous tolerance for all spatial, spectral and marked variables
in the two-corner test. No width depends on either displacement or mask. -/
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

namespace Beam

def TwinWindow (hn : 3 ≤ N) (hR : Regular N R) (A B : Beam N) (d : ℝ) :=
  ∃ ε δ : ℝ, ∃ hδ : 0 < δ, d ≤ δ ∧ RadialPatch hn hR A.edge A.stop ε δ ∧
    ∀ W V : Slab, A.time - d < W.lo → W.hi < A.time + d →
      B.time - d < V.lo → V.hi < B.time + d →
      ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → Twins hn hR A B W V d ε hδ f

variable {A B : Beam N}

theorem twin_window (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    (he : A.edge = B.edge)
    (hy : A.stop ≠ tip (A.edge+1)) (hx : A.start ≠ tip (A.edge+1))
    (hw : B.stop ≠ tip (A.edge+1))
    (hA : dist A.stop (tip (A.edge+1)) + dist A.start (tip (A.edge+1)) = A.time)
    (hB : dist A.stop (tip (A.edge+1)) + dist B.stop (tip (A.edge+1)) = B.time)
    (ht : dist A.stop (tip (A.edge+1)) < 1/2) :
    ∀ᶠ d : ℝ in 𝓝 0, TwinWindow hn hR A B d := by
  obtain ⟨a,ha,htest⟩ := Radial.double_response hy (dist_pos.mpr hx) (dist_pos.mpr hw)
  obtain ⟨ε,δ,_,hε,hδ,hδ',_,hp⟩ := radial_local h₅ hn hR (dist_pos.mpr hy) ht ha
  filter_upwards [radial_gate h₅ A.edge ha,eventually_lt_nhds hδ] with d hg hd
  refine ⟨ε,δ,hδ,hd.le,hp,?_⟩
  intro W V hlo hhi hlo' hhi' f hf hk k
  have hs := hg.size
  obtain ⟨M,hM,hm⟩ := htest δ hδ (hδ'.trans hε) W V
    (by rw [hA]; linarith) (by rw [hA]; linarith)
    (by rw [hB]; linarith) (by rw [hB]; linarith) f hf hk k
  refine ⟨M,hM,?_⟩
  intro h hh z hz G x hx hx' y hy hy' w hw hw' p hP q hQ
  have hb := hm h hh _ (hg.center z hz) y (closedBall_subset_closedBall hε hy)
    _ (hg.radius z hz w _ hw) _ (hg.radius z hz x _ hx)
    p (closedBall_subset_closedBall hs hP) q (closedBall_subset_closedBall hs hQ)
    _ (hg.angle z hz) _ (radial_azimuth G A.edge hx') _ (radial_azimuth G A.edge hy')
    _ (hg.angle z hz) _ (radial_azimuth G A.edge hy') _ (radial_azimuth G A.edge hw')
    A.time B.time
  have h₁ (t : ℝ) := A.actual_right W G hx' hy' (exp_pos (Radial.tick δ t)) h p A.time
  have h₂ (t : ℝ) := B.actual_left V G hy' hw' (exp_pos (Radial.tick δ t)) h q B.time
  simp_rw [h₁,h₂,← he]
  exact hb

end Beam
end Polygon.Transfer.NormalForm.Sectors

