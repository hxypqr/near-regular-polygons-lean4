import Polygon.OrbitSpatialWavePass
import Polygon.OrbitSpatialWaveSymmetry

/-! # The same Duhamel loss for the adjoint slots -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Evolution ContinuousLinearMap

lemma pass_reverse (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) (K : Body)
    (h : ℝ) (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) (f : Ambient) :
    adjoint (Y.passes Z hc hd K h S i) f = mirrorWave (Y.passes Z hc hd K h S i (mirrorWave f)) := by
  rw [passes,TimeSlot.wave_eq]
  exact padded_reverse (smooth_diagonal _ _ _ _ _) f

theorem reverse_duhamel (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ (f : Ambient) (u v g : ℝ → Mass K),
      let T := elapsed P S i
      let w := (closed K).orthogonalProjectionOnto (mirrorWave f)
      let H := (S.label i).bandpass_away hc hd
      Forced K T u v g → ∀ ε : ℝ, (∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ ε) →
        ‖mirrorWave (u T).val - adjoint (Y.passes Z hc hd K h S i) f‖ ≤
        T*ε*T + ‖u 0 - localCos K H 0 h r w‖ + T*‖v 0 - localVelocity H h r w‖ +
          M*h^k*‖f‖ := by
  obtain ⟨M,hM,he⟩ := pass_duhamel hz hc hd i hδ k
  refine ⟨M,hM,?_⟩
  intro K h hh r hr f u v g T w H hu ε hε
  have hest := he K h hh r hr (mirrorWave f) u v g hu ε hε
  rw [mirror_norm f] at hest
  rw [pass_reverse,← mirror_sub,mirror_norm]
  exact hest

end Polygon.Transfer.NormalForm.Sectors.Mesh
