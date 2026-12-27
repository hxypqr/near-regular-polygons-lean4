import Polygon.OrbitSpatialForcingPass
import Polygon.OrbitSpatialForcingPair

/-! # A physical pass with both launch errors reduced to the free plane -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}


set_option maxHeartbeats 600000 in
theorem pass_planar (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ (b d u a : ℝ → Ambient) (z : space N),
      let T := elapsed P S i
      let H := (S.label i).bandpass_away hc hd
      Arena z K → ∀ ε α g ρ : ℝ, 0 < g → g+r ≤ ρ →
      ∀ {x ξ p v y e : Plane} {c w : List (Fin N)} {j l : Option (Fin N)},
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      (∀ s ∈ Icc (0:ℝ) T, ∃ q F u', PhysicalSweep z K p v s q F u' ∧ FlatDisk z K F ρ) →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ s : ℝ, |s| ≤ r → TubeJet b d s (center x ξ s) g α) →
      (∀ s ∈ Icc (0:ℝ) T, TubeJet u a s (center x ξ s) g ε) →
      let f := view K z c j (b 0)
      ‖view K z (c++w) l (u T) - Y.passes Z hc hd K h S i f‖ ≤
        T*(2*ε)*T +
        (2*‖u 0 - planarFilter H h r b‖ + signalMass H * (4*r^2*α)) +
        T*(2*‖a 0 - (-Complex.I / (h:ℂ)) • planarFilter (momentum_away H) h r b‖ +
          (1/h)*(signalMass (momentum_away H) * (4*r^2*α))) + M*h^k*‖f‖ := by
  obtain ⟨M,hM,he⟩ := pass_tube hz hc hd i hδ k
  refine ⟨M,hM,?_⟩
  intro K h hh r hr b d u a z T H hK ε α g ρ hg hρ x ξ p v y e c w j l J hw hf hj hl hb hu f
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨hp,hv⟩ := wall_cauchy hK J hj H hh hb hρ hr'.le (u 0) (a 0)
  have hs := he K h hh r hr f u a z hK ε g ρ hg (by linarith) J hw hf hj hl hu
  simp only [massView_apply] at hp hv
  exact hs.trans (add_le_add (add_le_add (add_le_add le_rfl hp)
    (mul_le_mul_of_nonneg_left hv hw.sweep.nonnegative)) le_rfl)

end Polygon.Transfer.NormalForm.Sectors.Mesh
