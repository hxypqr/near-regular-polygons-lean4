import Polygon.OrbitSpatialWaveComparison
import Polygon.OrbitHexWaveSommerfeldMaskTest
import Polygon.OrbitSpatialRepresentative

/-! # Duhamel control for the physical single and double steps -/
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

theorem pass_duhamel (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ (f : Ambient) (u v g : ℝ → Mass K),
      let T := elapsed P S i
      let w := (closed K).orthogonalProjectionOnto f
      let H := (S.label i).bandpass_away hc hd
      Forced K T u v g → ∀ ε : ℝ, (∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ ε) →
        ‖(u T).val - Y.passes Z hc hd K h S i f‖ ≤
        T*ε*T + ‖u 0 - localCos K H 0 h r w‖ + T*‖v 0 - localVelocity H h r w‖ +
          M*h^k*‖f‖ := by
  obtain ⟨M,hM,he⟩ := localized_duhamel ((S.label i).bandpass_away hc hd) hδ
    (elapsed_pos S i).le (Y.slot_confined hz (S.label i)).captures k
  refine ⟨M,hM,?_⟩
  intro K h hh r hr f u v g T w H hu ε hε
  rw [passes,TimeSlot.wave_eq,padded_apply]
  exact (he K h hh r hr w u v g hu ε hε).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((closed K).norm_orthogonalProjectionOnto_apply_le f) (by positivity)))

end Polygon.Transfer.NormalForm.Sectors.Mesh
