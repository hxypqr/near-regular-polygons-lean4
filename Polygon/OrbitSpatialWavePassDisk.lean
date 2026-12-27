import Polygon.OrbitSpatialWaveDiskForced

/-! # A physical single or double step from moving flat charts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Evolution Coherent.Moving Shear.Billiard

theorem pass_disk (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ (f : Ambient) (u v : ℝ → Ambient) (z : space N),
      let T := elapsed P S i
      let w := (closed K).orthogonalProjectionOnto f
      let H := (S.label i).bandpass_away hc hd
      Arena z K → ∀ ε : ℝ, (∀ s ∈ Icc (0:ℝ) T, DiskJet z K u v s ε) →
        ‖u T - Y.passes Z hc hd K h S i f‖ ≤
        T*(2*ε)*T + ‖restrictWave K (u 0) - localCos K H 0 h r w‖ + T*‖restrictWave K (v 0) - localVelocity H h r w‖ +
          M*h^k*‖f‖ := by
  obtain ⟨M,hM,he⟩ := pass_duhamel hz hc hd i hδ k
  refine ⟨M,hM,?_⟩
  intro K h hh r hr f u v z T w H hK ε hu
  obtain ⟨g,hg,hg'⟩ := disk_forced hK hu
  have ht : 0 ≤ T := (elapsed_pos S i).le
  have hest := he K h hh r hr f _ _ g hg (2*ε) hg'
  rw [← disk_mem (hu T (right_mem_Icc.mpr ht))]
  exact hest

end Polygon.Transfer.NormalForm.Sectors.Mesh
