import Polygon.OrbitWordParamConeJetPacketDisk

/-! # Uniform momentum separation on a growing disk of packet centers -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


def packetRadius (m : ℕ) (h : ℝ) := (h^reserve m)⁻¹

lemma packetRadius_ge (m : ℕ) (hh : 0 < h) (hu : h ≤ 1) : 1 ≤ packetRadius m h :=
  one_le_inv₀ (by positivity : 0 < h^reserve m) |>.mpr
    (Real.rpow_le_one hh.le hu (reserve_pos m).le)

lemma packetRadius_scale (m : ℕ) (hh : 0 < h) :
    √h * packetRadius m h = h^reserve m * h^angleExponent m := by
  rw [packetRadius,reserve_eq m hh,mul_comm _ (h^reserve m)⁻¹,
    inv_mul_cancel_left₀ (by positivity : h^reserve m ≠ 0)]

theorem packet_shift (m : ℕ) (hc : 0 < c) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v ξ : Plane, ∀ κ : ℝ,
      ‖v‖ ∈ Icc r R → |κ| ≤ R →
      c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir v‖ →
      ∀ y : Plane, ‖y‖ ≤ packetRadius m h →
      let w := v + √h • y
      ‖w‖ ∈ Icc (r/2) (R+1) ∧
      c/2 * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir w‖ := by
  have hl : Tendsto (fun h : ℝ => h^reserve m) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (reserve_pos m).ne'] using
      ((Real.continuous_rpow_const (q:=reserve m) (reserve_pos m).le).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  let B := |R|+1
  have hB : 0 < B := by unfold B;positivity
  have ht := hl.eventually (gt_mem_nhds (show 0 < min (min (r/2) 1) (c*r/(8*B)) by positivity))
  filter_upwards [ht,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h h₀ hh hu v ξ κ hv hk he y hy w
  change 0 < h at hh
  change h < 1 at hu
  obtain ⟨hs,hg⟩ := lt_min_iff.mp h₀
  have ha : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hw : ‖w-v‖ ≤ h^reserve m * h^angleExponent m := by
    rw [← packetRadius_scale m hh]
    unfold w
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hy (sqrt_nonneg _)
  have hw' : ‖w-v‖ ≤ min (r/2) 1 :=
    hw.trans ((mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hh.le hu.le ha)).trans hs.le)
  have hw₁ : ‖w‖ ∈ Icc (r/2) (R+1) := by
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hw'
    constructor
    · linarith [norm_sub_norm_le v w,norm_sub_rev v w,hv.1]
    linarith [norm_sub_norm_le w v,hv.2]
  have hw₂ := center_cost (half_pos hr) hw₁.1
    (hk.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one : |R| ≤ B)))
    (norm_pos_iff.mp (hr.trans_le hv.1)) ((norm_sub_rev v w).le.trans hw) ξ
  have h₃ : 2*B*(h^reserve m*h^angleExponent m)/(r/2) ≤ c/2*h^angleExponent m := by
    rw [div_le_iff₀ (half_pos hr)]
    have h₄ : h^reserve m ≤ c*r/(8*B) := hg.le
    rw [le_div_iff₀ (by positivity)] at h₄
    linarith [mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ h^angleExponent m)]
  refine ⟨hw₁,?_⟩
  linarith [show 0 ≤ c*h^angleExponent m*‖ξ‖ by positivity]

end Polygon.Transfer.NormalForm.Sectors.Coherent
