import Polygon.OrbitSpatialForcingGlue
import Polygon.OrbitSpatialWavePassDisk

/-! # A full pass along an arbitrary finite sequence of reflections

The bound only uses the initial Cauchy errors, duration and planar forcing.
In particular it does not sum a separate error over the collision times. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

set_option maxHeartbeats 500000 in
theorem pass_tube (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ (f : Ambient) (u a : ℝ → Ambient) (z : space N),
      let T := elapsed P S i
      let b := (closed K).orthogonalProjectionOnto f
      let H := (S.label i).bandpass_away hc hd
      Arena z K → ∀ ε d ρ : ℝ, 0 < d → d < ρ →
      ∀ {x ξ p v y e : Plane} {c w : List (Fin N)} {j l : Option (Fin N)},
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      (∀ s ∈ Icc (0:ℝ) T, ∃ q F u', PhysicalSweep z K p v s q F u' ∧ FlatDisk z K F ρ) →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ s ∈ Icc (0:ℝ) T, TubeJet u a s (center x ξ s) d ε) →
      ‖view K z (c++w) l (u T) - Y.passes Z hc hd K h S i f‖ ≤
        T*(2*ε)*T + ‖restrictWave K (view K z c j (u 0)) - localCos K H 0 h r b‖ +
          T*‖restrictWave K (view K z c j (a 0)) - localVelocity H h r b‖ + M*h^k*‖f‖ := by
  obtain ⟨M,hM,he⟩ := pass_disk hz hc hd i hδ k
  refine ⟨M,hM,?_⟩
  intro K h hh r hr f u a z T b H hK ε d ρ hd' hρ x ξ p v y e c w j l J hw hf hj hl hjet
  obtain ⟨B⟩ := Readings.of_flat hf
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.sweep.nonnegative
  have ht : T ∈ Icc (0:ℝ) T := right_mem_Icc.mpr hw.sweep.nonnegative
  have hz' : PhysicalSweep z K p v 0 [] p v := by
    obtain ⟨g,_,q,e,_,hg⟩ := hw.prefix le_rfl hw.sweep.nonnegative
    obtain ⟨rfl,rfl,rfl⟩ := hg.zero rfl
    exact hg
  have h₁ := B.read_match hK J h₀ hz' hj hd' hρ.le (hjet _ h₀).both.1
  have h₂ := B.read_match hK J h₀ hz' hj hd' hρ.le (hjet _ h₀).both.2
  have h₃ := B.read_match hK J ht hw hl hd' hρ.le (hjet _ ht).both.1
  rw [List.append_nil] at h₁ h₂
  have hu := he K h hh r hr f (B.read c u) (B.read c a) z hK ε
    (fun t ht => B.disk_jet hK J hd' hρ hjet ht)
  rw [h₁,h₂,h₃] at hu
  exact hu

end Polygon.Transfer.NormalForm.Sectors.Mesh
