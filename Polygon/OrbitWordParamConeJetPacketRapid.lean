import Polygon.OrbitWordParamConeJetPacketNear

/-! # Nonstationary decay without a compact support assumption -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


lemma radial_disk_far (ha : PacketJets a m h d k M) (hm : 0 ≤ M)
    (hh : 0 < h) (hu : h ≤ 1) (hq : q ≤ reserve m*k)
    (hy : packetRadius m h ≤ ‖y‖) (v ξ : Plane) (κ : ℝ) :
    ‖radialIntegral v ξ (√h) κ (diskPiece a y)‖ ≤ 16*M*h^q*weight y := by
  apply radial_disk_bound
  intro u hu'
  exact (ha.far hh hy u hu').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu hq) (by positivity))
    (weight_nonneg y))

theorem packet_rapid (m : ℕ) (hc : 0 < c) (hr : 0 < r) (R q : ℝ) :
    ∃ (d k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ (v ξ : Plane) (κ M : ℝ) (a : Plane → ℂ),
      ‖v‖ ∈ Icc r R → |κ| ≤ R → 0 ≤ M →
      c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir v‖ →
      PacketJets a m h d k M →
      ‖radialIntegral v ξ (√h) κ a‖ ≤ C*M*h^q := by
  obtain ⟨d,C,hC,he⟩ := radial_disk_near m hc hr R q
  obtain ⟨k,_,hk⟩ := sufficient_order (reserve_pos m) 0 q
  rw [add_zero] at hk
  have hw : 0 ≤ ∫ y, weight y := integral_nonneg weight_nonneg
  refine ⟨d,k,(C+16)*(∫ y, weight y),by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hg hh hu v ξ κ M a hv hκ hm hξ ha
  change 0 < h at hh
  change h < 1 at hu
  rw [radial_average ha.integrable]
  refine (norm_integral_le_of_norm_le (weight_int.const_mul ((C+16)*M*h^q)) ?_).trans_eq ?_
  · filter_upwards with y
    rw [norm_mul,norm_phase,one_mul]
    have hl : 0 ≤ weight y := weight_nonneg y
    rcases le_total ‖y‖ (packetRadius m h) with hy|hy
    · refine (hg v ξ κ M a k hv hκ hm hξ ha y hy).trans ?_
      gcongr
      linarith
    refine (radial_disk_far ha hm hh hu.le hk hy _ _ _).trans ?_
    gcongr
    linarith
  rw [integral_const_mul]
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent
