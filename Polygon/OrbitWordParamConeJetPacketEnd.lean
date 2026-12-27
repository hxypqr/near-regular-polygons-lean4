import Polygon.OrbitWordParamConeJetPacketGateTest

/-! # Physical end tests from a separated endpoint covector -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


open Transfer.Ray
namespace Moving

theorem separated_test (m : ℕ) (hc : 0 < c) (hr : 0 < r) (R q : ℝ) :
    ∃ (d k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ (x ξ o : Plane) (κ : ℝ), dist x o ∈ Icc r R → |κ| ≤ R →
    c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir (x-o)‖ →
    EndTest m d k (C*h^q) h x ξ o κ := by
  obtain ⟨d,k,C,hC,he⟩ := packet_rapid m hc hr R q
  refine ⟨d,k,C*2^d,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
      with h hg hh hu x ξ o κ ho hk hξ
  change 0 < h at hh
  change h < 1 at hu
  intro a M hm ha f U L hL hf hU
  rw [state_radial hh _ _ o κ,norm_mul,norm_mul,Hexagon.Packet.norm_phase,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hu.le)).trans ?_
  refine (hg (x-o) ξ κ _ _ (by rwa [←dist_eq_norm]) hk (by positivity : 0 ≤ 2^d*L*M)
    hξ (ha.symbol_mul x ⟨hh,hu.le⟩ hL hm hf hU)).trans_eq ?_
  ring

end Moving
end Polygon.Transfer.NormalForm.Sectors.Coherent
