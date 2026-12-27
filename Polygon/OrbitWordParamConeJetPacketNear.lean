import Polygon.OrbitWordParamConeJetPacketJets

/-! # Compensation of the growing number of unit disk tests -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


lemma disk_compensate (hh : 0 < h) (hu : h ≤ 1)
    (hy : ‖y‖ ≤ packetRadius m h) (q : ℝ) :
    h^(q+reserve m*4) ≤ 16*h^q*weight y := by
  have h₁ : (1+‖y‖)^4 ≤ 16*(h^(reserve m*4))⁻¹ := by
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_mul_natCast hh.le,←inv_pow,
      show (16:ℝ) = 2^4 by norm_num, ←mul_pow]
    rw [two_mul]
    exact pow_le_pow_left₀ (by positivity) (add_le_add (packetRadius_ge m hh hu) hy) _
  rw [le_weight_iff,Real.rpow_add hh]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ h^q*h^(reserve m*4))).trans_eq ?_
  field_simp

theorem radial_disk_near (m : ℕ) (hc : 0 < c) (hr : 0 < r) (R q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ (v ξ : Plane) (κ M : ℝ) (a : Plane → ℂ) (k : ℕ),
      ‖v‖ ∈ Icc r R → |κ| ≤ R → 0 ≤ M →
      c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir v‖ →
      PacketJets a m h d k M → ∀ y : Plane, ‖y‖ ≤ packetRadius m h →
      ‖radialIntegral (v+√h • y) ξ (√h) κ (diskPiece a y)‖ ≤ C*M*h^q*weight y := by
  obtain ⟨d,C,hC,he⟩ := radial_rapid m (half_pos hc) (half_pos hr) (R+1) 0 (q+reserve m*4)
  obtain ⟨L,hL,hl⟩ := diskWindow_jets d
  refine ⟨d,C*2^d*L*16,by positivity,?_⟩
  filter_upwards [he,packet_shift m hc hr R,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hg hs hh hu v ξ κ M a k hv hk hm hξ ha y hy
  change 0 < h at hh
  change h < 1 at hu
  obtain ⟨hw,hw'⟩ := hs _ _ _ hv hk hξ y hy
  have hp : BallJets (diskPiece a y) d (2^d*M*L*h^(0:ℝ)) := by
    rw [Real.rpow_zero,mul_one]
    exact (ha.near hh hu.le hy).mul hl hm hL
  have h₁ : weight ξ ≤ 1 := by
    rw [weight,Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by simp) (by norm_num))
  refine (hg _ _ _ _ _ hw (hk.trans (by linarith)) (by positivity) hw' hp).trans ?_
  refine (mul_le_of_le_one_right (by positivity) h₁).trans ?_
  refine (mul_le_mul_of_nonneg_left (disk_compensate hh hu.le hy q) (by positivity :
    0 ≤ C*(2^d*M*L))).trans_eq ?_
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent
