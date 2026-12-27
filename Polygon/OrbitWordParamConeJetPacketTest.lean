import Polygon.OrbitWordParamConeJetPacketTerminal
import Polygon.OrbitWordParamConeJetPacketState

/-! # Nonstationary testing in physical coordinates with a local symbol -/

noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular

open Set Real Filter Topology OrbitMark Transfer.Ray Hexagon.Packet.Spectral
open NormalForm NormalForm.Sectors NormalForm.Sectors.Coherent

variable {N : ℕ} [NeZero N] {b D r : ℝ}

open MeasureTheory Hexagon.Packet

theorem terminal_state (m : ℕ) (hb : 0 < b) (hd : b ≤ D)
    (hr : 0 < r) (R q : ℝ) :
    ∃ (d k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ {z : space N} {K : Body} {ρ t : ℝ} {x ξ : Plane},
    0 < ρ → b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*D → Transport z K ρ (h^angleExponent m) t x ξ →
    ∃ (c : List (Fin N)) (p u : Plane), Lift z K x ξ c p u ∧
    ∃ (w : List (Fin N)) (y v : Plane), PhysicalSweep z K p u t w y v ∧
    ∀ (s : List (Fin N)), s.length ≤ 1 → ∀ i : Fin N,
      let o := Path.iso z s (point i z)
      dist y o ∈ Icc r R → ∀ κ ∈ Icc (0:ℝ) R,
      ∀ (a : Plane → ℂ) (M : ℝ), 0 ≤ M → PacketJets a m h d k M →
      ∀ (f : Plane → ℂ) (U : Set Plane) (L : ℝ), 0 ≤ L →
      SymbolAt (Moving.dephase o h κ f) d L U →
      (∀ u ∈ tsupport a, y+√h • u ∈ U) →
      ‖∫ p, f p * Moving.state a h y (‖ξ‖ • v) p‖ ≤ C*L*M*h^q := by
  obtain ⟨d,k,C,hC,he⟩ := terminal_packet (N:=N) m hb hd hr R q
  refine ⟨d,k,C*2^d,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hg hh hu z K ρ t x ξ hρ hlo hhi H
  change 0 < h at hh
  change h < 1 at hu
  obtain ⟨c,p,u,hl,w,y,v,hw,ht⟩ := hg hρ hlo hhi H
  refine ⟨c,p,u,hl,w,y,v,hw,?_⟩
  intro s hs i o ho κ hk a M hm ha f U L hL hf hU
  rw [Moving.state_radial hh _ _ o κ,norm_mul,norm_mul,norm_phase,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hu.le)).trans ?_
  refine (ht s hs i ho κ hk _ _ (by positivity : 0 ≤ 2^d*L*M)
    (ha.symbol_mul y ⟨hh,hu.le⟩ hL hm hf hU)).trans_eq ?_
  ring

end Polygon.Transfer.Shear.Billiard.Angular
