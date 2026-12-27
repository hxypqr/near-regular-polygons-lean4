import Polygon.OrbitSpatialWaveField
import Polygon.OrbitSpatialWaveReverse

/-! # A single physical step estimated entirely by full-plane fields -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Evolution

theorem pass_field (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ (f : Ambient) (u v d g : ℝ → Ambient),
      let T := elapsed P S i
      let w := (closed K).orthogonalProjectionOnto f
      let H := (S.label i).bandpass_away hc hd
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt u (v t) t) →
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt v (g t + d t) t) →
      (∀ t ∈ Icc (0:ℝ) T, TraceLap K (u t) (d t)) → ∀ ε : ℝ, (∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ ε) →
        ‖(restrictWave K (u T)).val - Y.passes Z hc hd K h S i f‖ ≤
        T*ε*T + ‖restrictWave K (u 0) - localCos K H 0 h r w‖ + T*‖restrictWave K (v 0) - localVelocity H h r w‖ +
          M*h^k*‖f‖ := by
  obtain ⟨M,hM,he⟩ := pass_duhamel hz hc hd i hδ k
  refine ⟨M,hM,?_⟩
  intro K h hh r hr f u v d g T w H hu hv hd' ε hε
  exact he K h hh r hr f _ _ _ (forced_of_field hu hv hd') ε (fun t ht =>
    ((closed K).norm_orthogonalProjectionOnto_apply_le (g t)).trans (hε t ht))

end Polygon.Transfer.NormalForm.Sectors.Mesh
